package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
)

// Function values that run code that go2lean does not see (issue #1151).
//
// The model of a function value is a function to GoM: it cannot change the heap or the
// package-level variables. The translator checks this for each literal and each named
// function of the program (checkHeapUses). But a contract is for all values of a
// function parameter, and a caller that go2lean does not translate can give a function
// that writes a node, also if the call does not give it the node: it can have the
// pointer already, or call a function of the package that changes a variable. So
//
//   - a translated function that uses the state of the package can call such a function value
//     itself, if it gives and gets no memory: the result and all of the state are unknown after
//     the call (findUnseenCalls). In another form, such as a call of a function with no state
//     that runs it, it is an error;
//   - a //lean:trusted function that runs such code has no frame: its axiom does not
//     say that something stays the same.
//
// A function value is known if it is a literal, a named function, a local variable that
// only gets known values, a package-level variable that does not change, or the result
// of a function that gives back known values. A field, an element, a parameter and a
// variable that changes are not known. A value that holds function values (an exec.Cmd, a
// http.Client) is known if the body made it, no function of the program gets it, and the
// body writes only known values to fields. For a parameter, the call decides: each(xs, lit)
// runs only lit.
//
// A value of a type parameter can be or hold a function value: the types at the call
// decide. A function value that goes to an interface counts as run, since its type does
// not show from there on.
//
// An interface of the program is a sum of the types that go2lean knows, so its methods
// are not such code: a contract says nothing about a value of another type.

// codeUse is the function values that something is or runs: the parameters of the
// function around it, and open for one that go2lean does not know.
//
// openType is for one in a value of a type parameter: there is one only if a call has a
// type with function values for the type parameter (atTypes).
type codeUse struct {
	open     bool
	openType bool
	// trusted is for one that a //lean:trusted function gave: go2lean does not check
	// that it does not write its arguments (unseenmemory.go).
	trusted bool
	// panics is for a panic with a value that can have memory: the code that recovers it
	// can write the memory, as a function value can (unseenmemory.go).
	panics bool
	params map[int]bool
}

func (u *codeUse) add(o codeUse) {
	u.open = u.open || o.open
	u.openType = u.openType || o.openType
	u.trusted = u.trusted || o.trusted
	u.panics = u.panics || o.panics
	for i := range o.params {
		if u.params == nil {
			u.params = map[int]bool{}
		}
		u.params[i] = true
	}
}

func (u codeUse) known() bool { return !u.open && !u.openType && len(u.params) == 0 }

// any tells if there is a panic, or a function value that known, or the check of the
// arguments of function values, does not cover.
func (u codeUse) any() bool { return !u.known() || u.trusted || u.panics }

func (u codeUse) same(o codeUse) bool {
	return u.open == o.open && u.openType == o.openType && u.trusted == o.trusted && u.panics == o.panics && maps.Equal(u.params, o.params)
}

// codeRun is the summary of a function: the function values that it runs, and those
// that it can give back, or that a function value that it gives back runs.
//
// gets has the function values that get the memory of each parameter (the receiver is
// -1), and table those that get the memory of a package-level variable (unseenmemory.go).
type codeRun struct {
	trusted     bool // it is a //lean:trusted function
	runs, gives codeUse
	gets        map[int]codeUse
	table       codeUse
}

// findCodeRuns computes codeRuns for each function that the package declares: a least
// fixed point over the calls.
func (t *translator) findCodeRuns() {
	t.codeRuns = map[*types.Func]*codeRun{}
	var bodies []*codeBody
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		trusted := docHas(fd.Doc, "//lean:trusted")
		if fd.Body == nil {
			r := &codeRun{trusted: trusted, runs: codeUse{open: true}, gives: codeUse{open: true}}
			if sig := fn.Type().(*types.Signature); holdsFuncValue(sig.Params()) {
				r.gets = map[int]codeUse{}
				for i := range sig.Params().Len() {
					r.gets[i] = codeUse{open: true}
				}
			}
			t.codeRuns[fn] = r
			return
		}
		t.codeRuns[fn] = &codeRun{trusted: trusted}
		bodies = append(bodies, t.newCodeBody(fn, fd.Type, fd.Body))
	})
	for changed := true; changed; {
		changed = false
		for _, b := range bodies {
			old := t.codeRuns[b.fn]
			r := &codeRun{trusted: old.trusted}
			b.run(func(_ ast.Node, u codeUse) { r.runs.add(u) })
			r.gives = b.gives()
			if holdsFuncValue(b.fn.Type().(*types.Signature).Results()) {
				// A literal, a named function or a method value in the result runs what its
				// body runs, when the caller calls it: return func(x []byte) { f(x) }.
				r.gives.add(r.runs)
			}
			if !old.runs.same(r.runs) || !old.gives.same(r.gives) {
				t.codeRuns[b.fn] = r
				changed = true
			}
		}
	}
}

// codeRunOf gives the summary of a function of the program, or nil.
func (t *translator) codeRunOf(fn *types.Func) *codeRun {
	fn = fn.Origin()
	if fn.Pkg() == t.pkg {
		return t.codeRuns[fn]
	}
	if t.isDep(fn.Pkg()) {
		return t.depModelOf(fn).codeRuns[funcKey(fn)]
	}
	return nil
}

// codeBody is a body with what its local variables can hold.
type codeBody struct {
	t      *translator
	fn     *types.Func // or nil for the value of a variable
	body   ast.Node
	params map[types.Object]int
	vals   map[types.Object][]ast.Expr // the values of a local variable; nil is not known
	busy   map[types.Object]bool

	// stored is the values that the body writes to a field, an element or through a
	// pointer. shared: code out of the body can also write to a struct of the body that
	// holds function values. Both count for each such struct (holderCode).
	stored []ast.Expr
	shared bool

	inStored bool // holderCode runs

	// boxed is the values that go to an interface. If one holds a function value, the
	// type does not show it from there on, so it counts as run.
	boxed []ast.Expr
	// noTypeParams: a value of a type parameter does not count as code that the library
	// runs (codeArg). The summaries count it, since a call can have a function type for it.
	noTypeParams bool
}

func (t *translator) newCodeBody(fn *types.Func, ty *ast.FuncType, body ast.Node) *codeBody {
	b := &codeBody{t: t, fn: fn, body: body, params: map[types.Object]int{}, vals: map[types.Object][]ast.Expr{}, busy: map[types.Object]bool{}}
	if fn != nil {
		sig := fn.Type().(*types.Signature)
		for i := 0; i < sig.Params().Len(); i++ {
			b.params[sig.Params().At(i)] = i
		}
		if sig.Recv() != nil {
			b.vals[sig.Recv()] = []ast.Expr{nil}
		}
	}
	set := func(l, r ast.Expr) {
		if l == nil {
			return
		}
		id, ok := ast.Unparen(l).(*ast.Ident)
		if !ok {
			if holdsFuncValue(t.typeOf(l)) {
				b.stored = append(b.stored, r)
			}
			return
		}
		o := t.info.ObjectOf(id)
		if v, ok := o.(*types.Var); ok && holdsFuncValue(v.Type()) {
			b.vals[o] = append(b.vals[o], r)
			b.shared = b.shared || isGlobalVar(v)
		}
	}
	// toOther notes that a value goes to a place of type ty, where go2lean does not follow it.
	toOther := func(ty types.Type, e ast.Expr) {
		if ty == nil || !holdsFuncValue(ty) {
			b.shared = b.shared || holdsFuncValue(t.typeOf(e))
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				if len(n.Lhs) == len(n.Rhs) {
					set(l, n.Rhs[i])
					if id, ok := l.(*ast.Ident); !ok {
						toOther(t.typeOf(l), n.Rhs[i])
					} else if o := t.info.ObjectOf(id); o != nil { // not _
						toOther(o.Type(), n.Rhs[i])
					}
				} else {
					set(l, callOf(n.Rhs[0]))
				}
			}
		case *ast.ValueSpec:
			for i, id := range n.Names {
				if len(n.Names) == len(n.Values) {
					set(id, n.Values[i])
					toOther(t.info.ObjectOf(id).Type(), n.Values[i])
				} else if len(n.Values) > 0 {
					set(id, callOf(n.Values[0]))
				}
			}
		case *ast.CaseClause:
			if o := t.info.Implicits[n]; o != nil {
				b.vals[o] = []ast.Expr{nil} // switch f := x.(type)
			}
		case *ast.RangeStmt:
			set(n.Key, nil)
			set(n.Value, nil)
		case *ast.UnaryExpr:
			if n.Op == token.AND && isFuncType(t.typeOf(n.X)) {
				set(n.X, nil)
			}
		case *ast.SendStmt:
			toOther(nil, n.Value)
		case *ast.CompositeLit:
			for _, e := range n.Elts {
				if kv, ok := e.(*ast.KeyValueExpr); ok {
					e = kv.Value
				}
				toOther(t.typeOf(n), e)
			}
		case *ast.CallExpr:
			switch tv := t.info.Types[n.Fun]; {
			case tv.IsType():
				toOther(tv.Type, n.Args[0])
			case !tv.IsBuiltin() && !t.isStdCall(n):
				for _, a := range n.Args {
					if !isFuncType(t.typeOf(a)) {
						toOther(nil, a)
					}
				}
				if sel, ok := ast.Unparen(n.Fun).(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil {
					toOther(nil, sel.X)
				}
			}
		case *ast.FuncLit:
			sig := t.typeOf(n).(*types.Signature)
			for i := 0; i < sig.Params().Len(); i++ {
				b.vals[sig.Params().At(i)] = []ast.Expr{nil}
			}
		}
		return true
	})
	t.intoInterface(body, sigOf(fn), func(e ast.Expr) { b.boxed = append(b.boxed, e) })
	return b
}

func sigOf(fn *types.Func) *types.Signature {
	if fn == nil {
		return nil
	}
	return fn.Type().(*types.Signature)
}

// intoInterface calls visit for each expression in n that goes to a place with an
// interface type and can hold a function value. The arguments of the library are not
// here: codeBody.run looks at all of them. sig is of the function around n.
func (t *translator) intoInterface(n ast.Node, sig *types.Signature, visit func(ast.Expr)) {
	isIface := func(ty types.Type) bool { return ty != nil && types.IsInterface(ty) && !isTypeParam(ty) }
	// to: the values es go to places with the types ty(i).
	to := func(es []ast.Expr, n int, ty func(i int) types.Type) {
		for i := 0; i < n; i++ {
			if len(es) == n {
				if isIface(ty(i)) && holdsFuncValue(t.typeOf(es[i])) {
					visit(es[i])
				}
			} else if len(es) == 1 { // a, b = f()
				if tup, ok := t.typeOf(es[0]).(*types.Tuple); ok && i < tup.Len() && isIface(ty(i)) && holdsFuncValue(tup.At(i).Type()) {
					visit(es[0])
				}
			}
		}
	}
	lhs := func(l ast.Expr) types.Type {
		if id, ok := ast.Unparen(l).(*ast.Ident); ok {
			if o := t.info.ObjectOf(id); o != nil {
				return o.Type()
			}
			return nil // _
		}
		return t.typeOf(l)
	}
	ast.Inspect(n, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			t.intoInterface(n.Body, t.typeOf(n).Underlying().(*types.Signature), visit)
			return false
		case *ast.AssignStmt:
			to(n.Rhs, len(n.Lhs), func(i int) types.Type { return lhs(n.Lhs[i]) })
		case *ast.ValueSpec:
			to(n.Values, len(n.Names), func(i int) types.Type { return lhs(n.Names[i]) })
		case *ast.ReturnStmt:
			if sig != nil {
				to(n.Results, sig.Results().Len(), func(i int) types.Type { return sig.Results().At(i).Type() })
			}
		case *ast.SendStmt:
			if c, ok := t.typeOf(n.Chan).Underlying().(*types.Chan); ok {
				to([]ast.Expr{n.Value}, 1, func(int) types.Type { return c.Elem() })
			}
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{n.Key, n.Value} {
				if l != nil && isIface(lhs(l)) && holdsFuncValue(t.typeOf(n.X)) {
					visit(n.X)
				}
			}
		case *ast.CompositeLit:
			for i, e := range n.Elts {
				var ty, key types.Type
				kv, _ := e.(*ast.KeyValueExpr)
				lit := t.typeOf(n)
				if p, ok := lit.Underlying().(*types.Pointer); ok { // []*T{{…}}
					lit = p.Elem()
				}
				switch u := lit.Underlying().(type) {
				case *types.Struct:
					if kv != nil {
						ty = t.info.ObjectOf(kv.Key.(*ast.Ident)).Type()
					} else {
						ty = u.Field(i).Type()
					}
				case *types.Map:
					ty, key = u.Elem(), u.Key()
				case *types.Slice:
					ty = u.Elem()
				case *types.Array:
					ty = u.Elem()
				}
				if kv != nil {
					e = kv.Value
					if key != nil {
						to([]ast.Expr{kv.Key}, 1, func(int) types.Type { return key })
					}
				}
				to([]ast.Expr{e}, 1, func(int) types.Type { return ty })
			}
		case *ast.CallExpr:
			if tv := t.info.Types[n.Fun]; tv.IsType() {
				to(n.Args, 1, func(int) types.Type { return tv.Type })
				return true
			}
			sig, ok := t.typeOf(n.Fun).Underlying().(*types.Signature)
			if !ok || t.isStdCall(n) {
				return true
			}
			num := len(n.Args)
			if len(n.Args) == 1 {
				if tup, ok := t.typeOf(n.Args[0]).(*types.Tuple); ok {
					num = tup.Len() // f(g())
				}
			}
			to(n.Args, num, func(i int) types.Type {
				last := sig.Params().Len() - 1
				if !sig.Variadic() || i < last {
					return sig.Params().At(i).Type()
				}
				ty := sig.Params().At(last).Type()
				if s, ok := ty.Underlying().(*types.Slice); ok && !n.Ellipsis.IsValid() {
					return s.Elem()
				}
				return ty
			})
		}
		return true
	})
}

// callOf gives e if it is a call: each result is then one of the values of the call.
func callOf(e ast.Expr) ast.Expr {
	if c, ok := ast.Unparen(e).(*ast.CallExpr); ok {
		return c
	}
	return nil
}

// isStdCall tells if c calls a function of the standard library by its name.
func (t *translator) isStdCall(c *ast.CallExpr) bool {
	fn := t.callee(c)
	return fn != nil && t.isStd(fn)
}

// isFuncType tells if ty is a function type, or a type parameter that can be one.
func isFuncType(ty types.Type) bool {
	if ty == nil {
		return false
	}
	if tp, ok := types.Unalias(ty).(*types.TypeParam); ok {
		i, _ := tp.Constraint().Underlying().(*types.Interface)
		for k := 0; i != nil && k < i.NumEmbeddeds(); k++ {
			e := i.EmbeddedType(k)
			if u, ok := e.(*types.Union); ok && u.Len() > 0 {
				e = u.Term(0).Type()
			}
			if isFuncType(e) {
				return true
			}
		}
		return false
	}
	_, ok := ty.Underlying().(*types.Signature)
	return ok
}

// holdsFuncValue tells if a value of type ty can hold a function value, other than in an
// interface. A value of a type parameter can: a call can have a function type for it.
func holdsFuncValue(ty types.Type) bool {
	return holdsFuncOnly(ty) || holdsTypeParam(ty)
}

// holdsFuncOnly is holdsFuncValue without the type parameters.
func holdsFuncOnly(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || isFuncType(ty) })
	return found
}

func holdsTypeParam(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || isTypeParam(ty) })
	return found
}

// holderCode gives the function values that the body, or code out of it, can write to a
// struct that the body has.
func (b *codeBody) holderCode() codeUse {
	u := codeUse{open: b.shared}
	if b.inStored {
		return u
	}
	b.inStored = true
	defer func() { b.inStored = false }()
	for _, e := range b.stored {
		u.add(b.value(e))
	}
	return u
}

// value gives the function values that e can be, or can hold.
func (b *codeBody) value(e ast.Expr) codeUse {
	u := b.valueOf(e)
	if e != nil && u.open {
		if ty := b.t.typeOf(e); holdsTypeParam(ty) && !holdsFuncOnly(ty) {
			u.open, u.openType = false, true
		}
	}
	return u
}

func (b *codeBody) valueOf(e ast.Expr) codeUse {
	t := b.t
	unknown := codeUse{open: true}
	if e == nil {
		return unknown
	}
	e = ast.Unparen(e)
	if tv := t.info.Types[e]; tv.IsNil() {
		return codeUse{}
	}
	isFunc := isFuncType(t.typeOf(e))
	var o types.Object
	switch x := e.(type) {
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			return b.value(x.X)
		}
		return unknown
	case *ast.StarExpr:
		if isFunc {
			return unknown
		}
		return b.value(x.X)
	case *ast.CompositeLit:
		var u codeUse
		for _, e := range x.Elts {
			if kv, ok := e.(*ast.KeyValueExpr); ok {
				e = kv.Value
			}
			u.add(b.arg(e))
		}
		return u
	case *ast.FuncLit:
		return codeUse{} // run looks at its body
	case *ast.IndexExpr:
		if _, ok := t.info.Instances[identOf(x.X)]; ok {
			return b.value(x.X)
		}
		if isFunc {
			return unknown
		}
		return b.value(x.X)
	case *ast.IndexListExpr:
		return b.value(x.X)
	case *ast.Ident:
		o = t.info.ObjectOf(x)
	case *ast.SelectorExpr:
		o = t.info.Uses[x.Sel]
		if v, ok := o.(*types.Var); ok && v.IsField() && !isFunc {
			return b.value(x.X)
		}
	case *ast.CallExpr:
		if t.info.Types[x.Fun].IsType() {
			return b.value(x.Args[0])
		}
		return b.result(x)
	}
	switch o := o.(type) {
	case *types.Func:
		return codeUse{} // run looks at the name
	case *types.Var:
		switch {
		case o.IsField():
			return unknown
		case isGlobalVar(o):
			return t.globalCode(o)
		}
		var u codeUse
		if !isFunc {
			u = b.holderCode()
		}
		if i, ok := b.params[o]; ok {
			u.add(codeUse{params: map[int]bool{i: true}})
		}
		if b.busy[o] {
			return u
		}
		b.busy[o] = true
		defer delete(b.busy, o)
		for _, v := range b.vals[o] {
			u.add(b.value(v))
		}
		return u
	}
	return unknown
}

func (t *translator) isStateVar(v *types.Var) bool { _, ok := t.stateVars[v]; return ok }

// globalCode is value for a package-level variable.
func (t *translator) globalCode(v *types.Var) codeUse {
	unknown := codeUse{open: true}
	if !isFuncType(v.Type()) && v.Pkg() != nil && v.Pkg() != t.pkg && !t.isDep(v.Pkg()) && !t.otherModule(v.Pkg()) {
		return codeUse{} // http.DefaultClient: the same as http.Get
	}
	if !isFuncType(v.Type()) || v.Pkg() != t.pkg || t.isStateVar(v) || t.globalBusy[v] {
		return unknown
	}
	if t.globalBusy == nil {
		t.globalBusy = map[*types.Var]bool{}
	}
	t.globalBusy[v] = true
	defer delete(t.globalBusy, v)
	for _, f := range t.files {
		for _, d := range f.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok {
				continue
			}
			for _, s := range g.Specs {
				vs, ok := s.(*ast.ValueSpec)
				if !ok {
					continue
				}
				for i, id := range vs.Names {
					if t.info.Defs[id] != v {
						continue
					}
					if len(vs.Values) == 0 {
						return codeUse{} // nil
					}
					if len(vs.Values) != len(vs.Names) {
						return unknown
					}
					b := t.newCodeBody(nil, nil, vs.Values[i])
					u := b.value(vs.Values[i])
					b.run(func(_ ast.Node, r codeUse) { u.add(r) })
					return u
				}
			}
		}
	}
	return unknown
}

// result gives the function values that the call c can give back.
func (b *codeBody) result(c *ast.CallExpr) codeUse {
	fn := b.t.callee(c)
	if fn == nil || types.IsInterface(typeOfRecv(fn)) {
		return codeUse{open: true}
	}
	if r := b.t.codeRunOf(fn); r != nil {
		u := b.at(c, r.gives)
		u.trusted = u.trusted || r.trusted && holdsFuncValue(b.t.typeOf(c))
		return u
	}
	if fn.Pkg() != nil && (b.t.isDep(fn.Pkg()) || b.t.otherModule(fn.Pkg())) {
		return codeUse{open: true}
	}
	// The standard library: its own code, and the function values that it gets.
	return b.args(c, b.arg)
}

// typeOfRecv gives the type of the receiver of fn, or the type of no value.
func typeOfRecv(fn *types.Func) types.Type {
	if r := fn.Type().(*types.Signature).Recv(); r != nil {
		return r.Type()
	}
	return types.Typ[types.Invalid]
}

// atTypes gives codeUse.openType of a function for its use with the name id: open if a
// type argument can hold a function value.
func (t *translator) atTypes(id *ast.Ident) codeUse {
	var u codeUse
	add := func(l *types.TypeList) {
		for i := 0; i < l.Len(); i++ {
			u.open = u.open || holdsFuncOnly(l.At(i))
			u.openType = u.openType || holdsTypeParam(l.At(i))
		}
	}
	add(t.info.Instances[id].TypeArgs)
	if fn, ok := t.info.Uses[id].(*types.Func); ok {
		ty := types.Unalias(typeOfRecv(fn))
		if p, ok := ty.(*types.Pointer); ok {
			ty = types.Unalias(p.Elem())
		}
		if n, ok := ty.(*types.Named); ok {
			add(n.TypeArgs())
		}
	}
	return u
}

// at gives u, the function values of a called function, for the arguments of the call c.
func (b *codeBody) at(c *ast.CallExpr, u codeUse) codeUse {
	out := codeUse{open: u.open, trusted: u.trusted, panics: u.panics}
	if u.openType {
		out.add(b.t.atTypes(calleeIdent(c)))
	}
	sig := b.t.typeOf(c.Fun).Underlying().(*types.Signature)
	for i := range u.params {
		if len(c.Args) == 1 && sig.Params().Len() > 1 { // f(g())
			out.open = true
			continue
		}
		for j, a := range c.Args {
			if j == i || sig.Variadic() && i == sig.Params().Len()-1 && j > i {
				out.add(b.arg(a))
			}
		}
	}
	return out
}

// arg gives the function values in the argument a.
func (b *codeBody) arg(a ast.Expr) codeUse {
	ty := b.t.typeOf(a)
	switch {
	case holdsFuncValue(ty) || b.t.info.Types[ast.Unparen(a)].IsNil():
		return b.value(a)
	}
	return codeUse{}
}

// args gives the function values in the arguments of the call c, and in its receiver.
func (b *codeBody) args(c *ast.CallExpr, arg func(ast.Expr) codeUse) codeUse {
	var u codeUse
	for _, a := range c.Args {
		u.add(arg(a))
	}
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && b.t.info.Selections[sel] != nil {
		u.add(arg(sel.X))
	}
	return u
}

// codeArg is arg for code that runs the function values that it gets.
func (b *codeBody) codeArg(a ast.Expr) codeUse {
	if b.noTypeParams && !holdsFuncOnly(b.t.typeOf(a)) {
		return codeUse{}
	}
	return b.arg(a)
}

// run calls visit with the function values that the body can run, also in its literals.
func (b *codeBody) run(visit func(at ast.Node, u codeUse)) {
	t := b.t
	for _, e := range b.boxed {
		visit(e, b.codeArg(e))
	}
	called := map[*ast.Ident]bool{}
	ast.Inspect(b.body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			if t.info.Types[n.Fun].IsType() || t.info.Types[n.Fun].IsBuiltin() {
				if isBuiltinCall(t.info, n, "panic") && (holdsMemory(t.typeOf(n.Args[0]), map[types.Type]bool{}) || holdsFuncOnly(t.typeOf(n.Args[0]))) {
					visit(n, codeUse{panics: true})
				}
				return true
			}
			fn := t.callee(n)
			if fn == nil {
				// It can be a function of the library, or one that gives the arguments to it.
				visit(n, b.value(n.Fun))
				visit(n, b.args(n, b.codeArg))
				return true
			}
			called[calleeIdent(n)] = true
			if t.treeQuiet(n) {
				return true
			}
			if reflectRuns(fn) {
				visit(n, codeUse{open: true}) // reflect.ValueOf(x), where x is an any with a function
				return true
			}
			if types.IsInterface(typeOfRecv(fn)) {
				for _, m := range t.namedMethods(fn.Name()) {
					if r := t.codeRunOf(m); r != nil {
						visit(n, b.at(n, r.runs))
					}
				}
				if t.isStd(fn) {
					visit(n, b.args(n, b.codeArg))
				}
			} else if r := t.codeRunOf(fn); r != nil {
				visit(n, b.at(n, r.runs))
			} else {
				visit(n, b.args(n, b.codeArg))
			}
		case *ast.SelectorExpr:
			// run := c.Run, for a value c of the library that holds function values.
			if sel := t.info.Selections[n]; sel != nil && sel.Kind() == types.MethodVal && !called[n.Sel] && t.isStd(sel.Obj().(*types.Func)) {
				visit(n, b.codeArg(n.X))
			}
		case *ast.RangeStmt:
			if isFuncType(t.typeOf(n.X)) {
				visit(n.X, b.value(n.X))
			}
		case *ast.Ident:
			// A function as a value: another function can run it with each argument.
			if fn, ok := t.info.Uses[n].(*types.Func); ok && !called[n] {
				if reflectRuns(fn) {
					visit(n, codeUse{open: true})
				}
				fns := []*types.Func{fn}
				if types.IsInterface(typeOfRecv(fn)) {
					fns = t.namedMethods(fn.Name())
				}
				for _, fn := range fns {
					r := t.codeRunOf(fn)
					if r == nil {
						continue
					}
					u := codeUse{open: r.runs.open, trusted: r.runs.trusted, panics: r.runs.panics}
					if r.runs.openType {
						u.add(t.atTypes(n))
					}
					sig := fn.Type().(*types.Signature)
					if in, ok := t.info.Instances[n].Type.(*types.Signature); ok {
						sig = in
					}
					for i := range r.runs.params {
						u.open = u.open || holdsFuncValue(sig.Params().At(i).Type())
					}
					visit(n, u)
				}
			}
		}
		return true
	})
}

// reflectRuns tells if fn is a method of reflect that runs a function value which came in
// an any (reflect.ValueOf(x).Call(nil)).
func reflectRuns(fn *types.Func) bool {
	return fn.Pkg() != nil && fn.Pkg().Path() == "reflect" && slices.Contains([]string{"Call", "CallSlice", "Seq", "Seq2"}, fn.Name())
}

// isStd tells if fn is a function of the standard library.
func (t *translator) isStd(fn *types.Func) bool {
	return fn.Pkg() == nil || fn.Pkg() != t.pkg && !t.isDep(fn.Pkg()) && !t.otherModule(fn.Pkg())
}

// gives gives the function values in the results of the function.
func (b *codeBody) gives() codeUse {
	var u codeUse
	res := b.fn.Type().(*types.Signature).Results()
	if !holdsFuncValue(res) {
		return u
	}
	named := res.Len() > 0 && res.At(0).Name() != ""
	for i := 0; named && i < res.Len(); i++ {
		if !holdsFuncValue(res.At(i).Type()) {
			continue
		}
		for _, v := range b.vals[res.At(i)] {
			u.add(b.value(v))
		}
		if !isFuncType(res.At(i).Type()) {
			u.add(b.holderCode())
		}
	}
	ast.Inspect(b.body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			for _, r := range n.Results {
				if tup, ok := b.t.typeOf(r).(*types.Tuple); ok && holdsFuncValue(tup) {
					u.open = true
				} else if !ok {
					u.add(b.arg(r))
				}
			}
		}
		return true
	})
	return u
}

// checkUnseenCode rejects a function value that go2lean does not know in the function
// fd, which uses the state of the package.
func (t *translator) checkUnseenCode(fd *ast.FuncDecl) {
	fn := t.funcObj(fd)
	if !t.heapFuncs[fn] || docHas(fd.Doc, "//lean:trusted") { // see openState
		return
	}
	var at []ast.Node
	b := t.newCodeBody(fn, fd.Type, fd.Body)
	b.noTypeParams = true
	b.run(func(n ast.Node, u codeUse) {
		if c, ok := n.(*ast.CallExpr); ok && (t.noFrame(t.callee(c)) || t.unseenCalls[c] || t.hasUnseen(c)) {
			return
		}
		if (u.open || len(u.params) > 0) && !slices.Contains(at, n) {
			at = append(at, n)
			if c, ok := n.(*ast.CallExpr); ok && t.runsAsm(t.callee(c)) {
				name := t.callee(c).Name()
				t.unsupportedFix(n, "a call of assembly in a function that uses the heap or a package-level variable that changes",
					"a call of "+name+", which runs assembly, in a function that uses the heap or a package-level variable that changes: go2lean does not know if the assembly writes them",
					"Call "+name+" in a function that does not use them, and give this function the result.")
				return
			}
			const what = "a call that can run a function value that go2lean does not see, in a function that uses the heap or a package-level variable that changes"
			t.unsupportedFix(n, what,
				what+": a caller can give a function that writes them, and the model does not have the write (issue #1151)",
				"Call the function value in a function that does not use them, and give this function the result. A function literal or a named function is fine here.")
		}
	})
}

// hasUnseen tells if c calls a function of the heap of the package by its name: the model of the
// function has the unknown state (findUnseenCalls), and so has its effect.
func (t *translator) hasUnseen(c *ast.CallExpr) bool {
	fn := t.calledFunc(c)
	if fn == nil || fn.Pkg() != t.pkg || !t.heapFuncs[fn.Origin()] {
		return false
	}
	if it, _ := t.ifaceCall(c); it != nil {
		return false
	}
	r := t.codeRuns[fn.Origin()]
	if r == nil {
		return false
	}
	if r.runs.openType {
		// The function itself has no error for a function value in a value of its type
		// parameter: the types at the call decide. If they are type parameters of this
		// function, the types at its own calls do (codeBody.at).
		if t.atTypes(calleeIdent(c)).open {
			return false
		}
	}
	fd := t.declOf(fn.Origin())
	return fd != nil && fd.Body != nil && !docHas(fd.Doc, "//lean:trusted")
}

// noFrame tells if fn is a trusted function of the package whose axiom lets it write all
// of the state (openState). A caller of it writes all of the state too.
func (t *translator) noFrame(fn *types.Func) bool {
	if fn == nil || !t.heapFuncs[fn.Origin()] || t.codeRuns[fn.Origin()].runs.known() && !t.outsideUses[fn.Origin()].runsArg {
		return false
	}
	fd := t.declOf(fn.Origin())
	return fd != nil && docHas(fd.Doc, "//lean:trusted")
}

// openState adds to u, the use of the state by the trusted function fn, that it can write
// all of it, if it can run code that go2lean does not see, or can lock a struct with a node.
func (t *translator) openState(fn *types.Func, u *stateUse) {
	if r, o := t.codeRuns[fn], t.outsideUses[fn]; (r == nil || r.runs.known()) && (o == nil || !o.runsArg) && !t.trustedAcquiresNodes(fn) {
		return
	}
	for _, tn := range t.markedTypes() {
		u.eff.write(tn, "*")
		u.eff.allocs[tn] = true
	}
	for v := range t.stateVars {
		u.eff.vars[v] = true
	}
	for _, p := range t.programImports() {
		if m := t.depModelOfPkg(p); m.err == nil && len(m.slots) > 0 {
			u.deps[p.Path()] = p
		}
	}
}
