package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Methods of a caller that go2lean does not translate (issue #1161).
//
// A contract holds for each error and for each value of an interface of the library, such as an
// io.Reader. A caller out of the program can give one whose method writes a node of the heap or
// calls a function of the package that changes a variable. The model of e.Error() or of
// io.ReadFull(r, b) does not show that. So in a function that uses the state, the state is an
// unknown one after a call that can run such a method: the model of the call is
// Heap.outside Mem.unknown (lean/Go2Lean/Heap.lean), and the function has no frame.
//
// A value is one of the caller if it comes from a parameter, from a node or a package-level
// variable that changes, or from a place that go2lean does not follow. An interface of the
// program is a sum of the types that go2lean knows, so it has a value of the caller only if one of
// these types can. An any is such a sum too, and it can hold an error of the caller. But code with
// no model, such as a //lean:trusted body, can assert that error to an interface of the program:
// then such an interface can have a value of the caller too (assertsToInterface, issue #1885).
//
// A function value that the caller gives has a rule of its own (unseencode.go). A function value of
// the program counts here if its code can run a method of the caller: a function literal or a
// method value that has one of its values, or a function that gets one as an argument.

// outsideUse says for a function if it can run a method of the caller, and if a result can have
// such a value: always, or only if an argument has one.
type outsideUse struct{ runs, runsArg, gives, givesArg bool }

// callerValue tells if a value of type ty can have in it a value of the caller whose methods the
// library or the model of a call can run.
func (t *translator) callerValue(ty types.Type) bool {
	if v, ok := t.callerValues[ty]; ok {
		return v
	}
	seen := map[types.Type]bool{}
	var walk func(ty types.Type, std bool) bool
	walk = func(ty types.Type, std bool) bool {
		if ty == nil || seen[ty] {
			return false
		}
		seen[ty] = true
		ty = types.Unalias(ty)
		if isTypeParam(ty) {
			return true // the type argument can be error
		}
		named, _ := ty.(*types.Named)
		if named != nil && named.Obj().Pkg() != nil {
			std = isStdPath(named.Obj().Pkg().Path())
			for a := range named.TypeArgs().Types() {
				if walk(a, false) {
					return true
				}
			}
		}
		switch u := ty.Underlying().(type) {
		case *types.Interface:
			// An any can hold an error. Only the library puts a value in an interface of its own
			// with no exported name.
			if isError(ty) || u.NumMethods() == 0 || std && (named == nil || named.Obj().Exported()) {
				return true
			}
			return !std && (t.assertsToInterface() || slices.ContainsFunc(t.sumTypes(u), func(ty types.Type) bool { return walk(ty, false) }))
		case *types.Signature:
			return true
		case *types.Pointer:
			return walk(u.Elem(), std)
		case *types.Slice:
			return walk(u.Elem(), std)
		case *types.Array:
			return walk(u.Elem(), std)
		case *types.Chan:
			return walk(u.Elem(), std)
		case *types.Map:
			return walk(u.Key(), std) || walk(u.Elem(), std)
		case *types.Struct:
			for f := range u.Fields() {
				if walk(f.Type(), std) {
					return true
				}
			}
		case *types.Tuple:
			for v := range u.Variables() {
				if walk(v.Type(), std) {
					return true
				}
			}
		}
		return false
	}
	out := walk(ty, false)
	if t.callerValues == nil {
		t.callerValues = map[types.Type]bool{}
	}
	t.callerValues[ty] = out
	return out
}

// assertsToInterface tells if the package, or one of the program that it imports, has a type
// assertion or a case of a type switch with an interface of the program that has methods.
func (t *translator) assertsToInterface() bool {
	if t.ifaceAsserts != nil {
		return *t.ifaceAsserts
	}
	found := false
	to := func(e ast.Expr) {
		if e == nil {
			return // x.(type)
		}
		ty := types.Unalias(t.typeOf(e))
		if isTypeParam(ty) {
			found = true // the type argument can be such an interface
			return
		}
		i, ok := ty.Underlying().(*types.Interface)
		if !ok || i.NumMethods() == 0 || isError(ty) {
			return
		}
		n, _ := ty.(*types.Named)
		found = found || n == nil || n.Obj().Pkg() == nil || !isStdPath(n.Obj().Pkg().Path())
	}
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.TypeAssertExpr:
				to(n.Type)
			case *ast.TypeSwitchStmt:
				for _, c := range n.Body.List {
					for _, e := range c.(*ast.CaseClause).List {
						if t.info.Types[e].IsType() {
							to(e)
						}
					}
				}
			}
			return !found
		})
	}
	for _, p := range t.programImports() {
		found = found || t.depModelOfPkg(p).ifaceAsserts
	}
	t.ifaceAsserts = &found
	return found
}

// sumTypes gives the types of the program that have the methods of i. The names decide. If
// go2lean does not know the types of a package, it gives any, which can hold each value.
func (t *translator) sumTypes(i *types.Interface) (out []types.Type) {
	for _, m := range t.methodTypes() {
		if !types.IsInterface(m.ty) && m.implements(i) {
			out = append(out, m.ty)
		}
	}
	for _, l := range t.depLocalTypes() {
		if l.unknown {
			return []types.Type{types.NewInterfaceType(nil, nil)}
		}
		if !types.IsInterface(l.ty) && l.implements(i) {
			out = append(out, l.ty)
		}
	}
	return out
}

// keepsQuiet tells if the function fn of the library only makes a value with its arguments and
// runs no method of them, or only keeps them.
func keepsQuiet(fn *types.Func) bool {
	if fn.Pkg() == nil {
		return false
	}
	path := fn.Pkg().Path()
	if path == "sync" || path == "sync/atomic" || path == "container/list" {
		return true
	}
	if fn.Signature().Recv() != nil {
		return false
	}
	switch path {
	case "bufio", "encoding/json", "encoding/csv":
		return strings.HasPrefix(fn.Name(), "New")
	case "io":
		return slices.Contains([]string{"LimitReader", "MultiReader", "MultiWriter", "TeeReader", "NopCloser", "NewSectionReader"}, fn.Name())
	case "errors":
		return fn.Name() == "New" || fn.Name() == "Join"
	}
	return false
}

// outsideBody is a function body with the values that each local variable gets.
type outsideBody struct {
	t      *translator
	fd     *ast.FuncDecl
	params map[types.Object]bool
	vals   map[types.Object][]ast.Expr // nil is a value that is not known
	busy   map[types.Object]bool
	args   bool // the arguments of the function are of the caller
}

func (t *translator) newOutsideBody(fd *ast.FuncDecl) *outsideBody {
	b := &outsideBody{t: t, fd: fd, params: map[types.Object]bool{}, vals: map[types.Object][]ast.Expr{}, busy: map[types.Object]bool{}}
	for _, p := range allParams(t.funcObj(fd).Signature()) {
		b.params[p] = true
	}
	root := func(e ast.Expr) types.Object {
		for {
			switch x := ast.Unparen(e).(type) {
			case *ast.Ident:
				return t.info.ObjectOf(x)
			case *ast.SelectorExpr:
				e = x.X
			case *ast.IndexExpr:
				e = x.X
			case *ast.SliceExpr:
				e = x.X
			case *ast.StarExpr:
				e = x.X
			default:
				return nil
			}
		}
	}
	set := func(l, r ast.Expr) {
		if l == nil {
			return
		}
		if o := root(l); o != nil {
			b.vals[o] = append(b.vals[o], r)
		}
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				if len(n.Lhs) == len(n.Rhs) {
					set(l, n.Rhs[i])
				} else {
					set(l, n.Rhs[0])
				}
			}
		case *ast.ValueSpec:
			for i, id := range n.Names {
				if len(n.Names) == len(n.Values) {
					set(id, n.Values[i])
				} else if len(n.Values) > 0 {
					set(id, n.Values[0])
				}
			}
		case *ast.RangeStmt:
			x := n.X
			if _, ok := t.typeOf(x).Underlying().(*types.Signature); ok {
				x = nil // the values that the function gives
			}
			set(n.Key, x)
			set(n.Value, x)
		case *ast.TypeSwitchStmt:
			var x ast.Expr
			switch s := n.Assign.(type) {
			case *ast.ExprStmt:
				x = s.X
			case *ast.AssignStmt:
				x = s.Rhs[0]
			}
			if a, ok := ast.Unparen(x).(*ast.TypeAssertExpr); ok {
				x = a.X // x.(type) has no type
			}
			for _, c := range n.Body.List {
				if o := t.info.Implicits[c]; o != nil {
					b.vals[o] = append(b.vals[o], x)
				}
			}
		case *ast.FuncLit:
			for _, f := range n.Type.Params.List {
				for _, id := range f.Names {
					set(id, nil)
				}
			}
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				if _, lit := ast.Unparen(n.X).(*ast.CompositeLit); !lit {
					set(n.X, nil) // other code can write it
				}
			}
		case *ast.CallExpr:
			// A function can put one argument in the memory of another.
			args := recvArgs(t, n)
			for i, a := range args {
				if o := root(a); o != nil && t.callerValue(t.typeOf(a)) && !types.IsInterface(t.typeOf(a)) {
					for j, v := range args {
						if i != j {
							b.vals[o] = append(b.vals[o], v)
						}
					}
				}
			}
		}
		return true
	})
	return b
}

// outside tells if the value e can have a value of the caller in it.
func (b *outsideBody) outside(e ast.Expr) bool {
	t := b.t
	if e == nil {
		return true
	}
	e = ast.Unparen(e)
	if tv := t.info.Types[e]; tv.Value != nil || tv.IsNil() || !t.callerValue(t.typeOf(e)) {
		return false
	}
	switch x := e.(type) {
	case *ast.Ident:
		o, ok := t.info.ObjectOf(x).(*types.Var)
		if !ok {
			return false // a function: it gets the values as arguments
		}
		if isGlobalVar(o) {
			return b.globalOutside(o)
		}
		if b.busy[o] {
			return false // the other values answer for it
		}
		b.busy[o] = true
		defer delete(b.busy, o)
		return b.params[o] && b.args || slices.ContainsFunc(b.vals[o], b.outside)
	case *ast.SelectorExpr:
		if s := t.info.Selections[x]; s == nil {
			o, ok := t.info.Uses[x.Sel].(*types.Var)
			return ok && b.globalOutside(o)
		} else if s.Kind() == types.MethodVal {
			return b.outside(x.X)
		} else if s.Kind() == types.MethodExpr {
			return false
		} else if t.isHeapPtrExpr(x.X) {
			return true
		}
		return b.outsidePart(x.X)
	case *ast.IndexExpr:
		return b.outsidePart(x.X)
	case *ast.SliceExpr:
		return b.outside(x.X)
	case *ast.TypeAssertExpr:
		return b.outsidePart(x.X)
	case *ast.StarExpr:
		return t.isHeapPtrExpr(x.X) || b.outsidePart(x.X)
	case *ast.UnaryExpr:
		return x.Op != token.AND || b.outsidePart(x.X)
	case *ast.CompositeLit:
		return slices.ContainsFunc(x.Elts, func(el ast.Expr) bool {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				if _, isMap := t.typeOf(x).Underlying().(*types.Map); isMap && b.outside(kv.Key) {
					return true
				}
				el = kv.Value
			}
			return b.outside(el)
		})
	case *ast.CallExpr:
		return b.callGives(x)
	case *ast.FuncLit:
		found := false
		ast.Inspect(x.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				found = found || b.callRuns(n)
			case *ast.ReturnStmt:
				found = found || slices.ContainsFunc(n.Results, b.outside)
			}
			return !found
		})
		return found
	}
	return true
}

// outsidePart is outside for a value that another one is a part of, or that has the type any.
func (b *outsideBody) outsidePart(e ast.Expr) bool {
	return !b.t.callerValue(b.t.typeOf(e)) || b.outside(e)
}

// globalOutside tells if the package-level variable o can have a value of the caller: if it
// changes. The init functions run before the caller gives anything.
func (b *outsideBody) globalOutside(o *types.Var) bool {
	t := b.t
	switch {
	case o.Pkg() == t.pkg:
		_, changes := t.stateVars[o]
		_, written := t.extWrites[o.Name()]
		return changes || written // also by another package of the module (issue #721)
	case t.isDep(o.Pkg()):
		m := t.depModelOf(o)
		return m.err != nil || !m.consts[o.Name()]
	}
	return false
}

// uses gives the outsideUse of the functions that the call c can call, or nil for a function
// of the library.
func (b *outsideBody) uses(c *ast.CallExpr) (out []*outsideUse) {
	if b.t.treeQuiet(c) {
		return nil
	}
	t := b.t
	fn := t.callee(c)
	all := &outsideUse{true, true, true, true}
	switch {
	case fn == nil:
		return []*outsideUse{all}
	case fn.Pkg() != nil && fn.Pkg() != t.pkg && !t.isDep(fn.Pkg()):
		if t.otherModule(fn.Pkg()) {
			return []*outsideUse{all}
		}
		return nil
	case fn.Pkg() == nil:
		return nil // the Error of an error
	}
	fns := []*types.Func{fn.Origin()}
	if types.IsInterface(typeOfRecv(fn)) {
		// The value can be one of the caller, also if the program has a method with that name.
		fns = t.namedMethods(fn.Name())
		out = append(out, &outsideUse{runsArg: true, givesArg: true})
	}
	for _, f := range fns {
		u := t.outsideUses[f.Origin()]
		if f.Pkg() != t.pkg {
			u = t.depModelOf(f).outsideUses[funcKey(f)]
		}
		if u == nil {
			u = all
		}
		out = append(out, u)
	}
	return out
}

// anyArg tells if an argument or the receiver of the call c has a value of the caller.
func (b *outsideBody) anyArg(c *ast.CallExpr) bool {
	return slices.ContainsFunc(recvArgs(b.t, c), b.outside)
}

// callGives tells if a result of the call c can have a value of the caller in it.
func (b *outsideBody) callGives(c *ast.CallExpr) bool {
	t := b.t
	if tv := t.info.Types[c.Fun]; tv.IsType() {
		return b.outsidePart(c.Args[0])
	} else if tv.IsBuiltin() {
		return slices.ContainsFunc(c.Args, b.outside)
	}
	us := b.uses(c)
	if us == nil {
		return b.anyArg(c)
	}
	return slices.ContainsFunc(us, func(u *outsideUse) bool { return u.gives || u.givesArg && b.anyArg(c) })
}

// callRuns tells if the call c can run a method of the caller.
func (b *outsideBody) callRuns(c *ast.CallExpr) bool {
	if b.t.treeQuiet(c) {
		return false
	}
	t := b.t
	if tv := t.info.Types[c.Fun]; tv.IsType() || tv.IsBuiltin() {
		return false
	}
	fn := t.callee(c)
	if fn == nil {
		return b.outside(c.Fun) || b.anyArg(c) // a function value
	}
	us := b.uses(c)
	if us == nil {
		return !keepsQuiet(fn) && b.anyArg(c)
	}
	return slices.ContainsFunc(us, func(u *outsideUse) bool { return u.runs || u.runsArg && b.anyArg(c) })
}

// rangeRuns tells if the loop n calls a function that can run a method of the caller: a range over
// a function value.
func (b *outsideBody) rangeRuns(n *ast.RangeStmt) bool {
	_, ok := b.t.typeOf(n.X).Underlying().(*types.Signature)
	return ok && b.outside(n.X)
}

// findOutsideUses computes outsideUses for each function that the package declares: a least
// fixed point over the calls.
func (t *translator) findOutsideUses() {
	t.outsideUses = map[*types.Func]*outsideUse{}
	var bodies []*outsideBody
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if fd.Body == nil {
			// Assembly has no other value of the caller than its arguments (see also checkUnseenCode).
			t.outsideUses[fn] = &outsideUse{runsArg: true, gives: true, givesArg: true}
			return
		}
		t.outsideUses[fn] = &outsideUse{}
		bodies = append(bodies, t.newOutsideBody(fd))
	})
	for changed := true; changed; {
		changed = false
		for _, b := range bodies {
			u := t.outsideUses[t.funcObj(b.fd)]
			old := *u
			b.args = false
			u.runs, u.gives = b.bodyUse()
			b.args = true
			u.runsArg, u.givesArg = b.bodyUse()
			changed = changed || old != *u
		}
	}
}

// bodyUse tells if the body can run a method of the caller, and if a result can have a value of
// the caller.
func (b *outsideBody) bodyUse() (runs, gives bool) {
	res := b.t.funcObj(b.fd).Signature().Results()
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			runs = runs || b.callRuns(n)
		case *ast.RangeStmt:
			runs = runs || b.rangeRuns(n)
		case *ast.ReturnStmt:
			gives = gives || slices.ContainsFunc(n.Results, b.outside)
		}
		return true
	})
	for v := range res.Variables() {
		gives = gives || slices.ContainsFunc(b.vals[v], b.outside)
	}
	return runs, gives
}

// findOutsideCalls finds the calls in the functions of the heap that can run a method of the
// caller, after findHeap found these functions. Such a function reads an input: what the method
// writes is not known.
func (t *translator) findOutsideCalls(funcs []*ast.FuncDecl) {
	t.outsideCalls, t.unseenCalls = map[*ast.CallExpr]bool{}, map[*ast.CallExpr]bool{}
	inputs := t.findUnseenCalls(funcs)
	for _, fd := range funcs {
		if fd.Body == nil || !t.heapFuncs[t.funcObj(fd)] || docHas(fd.Doc, "//lean:trusted") {
			continue
		}
		b := t.newOutsideBody(fd)
		b.args = true
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if c, ok := n.(*ast.CallExpr); ok && t.acquiresNodes(c) {
				t.outsideCalls[c], t.inputs[t.funcObj(fd)], inputs = true, true, true
			} else if ok && b.callRuns(c) {
				if fn := t.callee(c); fn != nil && fn.Pkg() == t.pkg && t.heapFuncs[fn.Origin()] {
					return true // the model of the function has it
				}
				t.outsideCalls[c], t.inputs[t.funcObj(fd)], inputs = true, true, true
			}
			return true
		})
	}
	if inputs {
		t.findInputs(funcs, t.inputs)
	}
}

// findUnseenCalls finds the calls of a function value that go2lean does not see (unseencode.go) in
// the functions of the heap, as findOutsideCalls does for the methods of the caller. It tells if
// there is one. checkUnseenCode rejects the forms that are not here.
func (t *translator) findUnseenCalls(funcs []*ast.FuncDecl) (found bool) {
	for _, fd := range funcs {
		fn := t.funcObj(fd)
		if fd.Body == nil || !t.heapFuncs[fn] || docHas(fd.Doc, "//lean:trusted") {
			continue
		}
		b := t.newCodeBody(fn, fd.Type, fd.Body)
		b.noTypeParams = true
		b.run(func(n ast.Node, u codeUse) {
			if c, ok := n.(*ast.CallExpr); ok && (u.open || len(u.params) > 0) && t.unseenCallOK(c) {
				t.outsideCalls[c], t.unseenCalls[c], t.inputs[fn], found = true, true, true, true
			}
		})
	}
	return found
}

// unseenCallOK tells if the model can have the call c of a function value that go2lean does not
// see. The function gets no memory that it could write or keep, and gives none: a result could
// be a slice of a node. An argument of a type parameter or an any is one as for a function with
// no state.
func (t *translator) unseenCallOK(c *ast.CallExpr) bool {
	sig := t.funcValueSig(c)
	if sig == nil {
		return false
	}
	if _, isLit := ast.Unparen(c.Fun).(*ast.FuncLit); isLit {
		return false // its body runs here
	}
	for p := range sig.Params().Variables() {
		iface, isIface := p.Type().Underlying().(*types.Interface)
		if mayShare(p.Type()) && !isTypeParam(p.Type()) && !(isIface && iface.Empty()) || holdsFuncOnly(p.Type()) {
			return false
		}
	}
	for r := range sig.Results().Variables() {
		if mayShare(r.Type()) || holdsFuncOnly(r.Type()) {
			return false
		}
	}
	return true
}

// outsideName gives the Lean function for the call c of outsideCalls.
func (t *translator) outsideName(c *ast.CallExpr) string {
	if t.unseenCalls[c] {
		return "Heap.outsideResult"
	}
	return "Heap.outside"
}

// checkOutsideCalls rejects a call of outsideCalls in a place where the model cannot take the
// state as unknown after it.
func (t *translator) checkOutsideCalls(fd *ast.FuncDecl) {
	if fd.Body == nil || len(t.outsideCalls) == 0 {
		return
	}
	const in = ", in a function that uses the heap or a package-level variable that changes, "
	reject := func(c *ast.CallExpr, n ast.Node, where, fix string) {
		what, writer, issue := "a call that can run a method of a value of the caller", "method", "1161"
		if t.unseenCalls[c] {
			what, writer, issue = "a call of a function value that go2lean does not see", "function", "1566"
		} else if t.acquiresNodes(c) {
			what, writer, issue = "a lock or an atomic in a struct that can reach a //lean:heap node", "other goroutine", "1922"
		}
		t.unsupportedFix(n, what+in+where, what+in+where+": the "+writer+" can write them, and the model takes them as unknown only after a call in the body (issue #"+issue+")", fix)
	}
	var stack []ast.Node
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		c, ok := n.(*ast.CallExpr)
		if !ok || !t.outsideCalls[c] {
			return true
		}
		if slices.ContainsFunc(stack, func(n ast.Node) bool { _, lit := n.(*ast.FuncLit); return lit }) {
			reject(c, c, "in a function literal", "Make the call in the function itself.")
			return true
		}
		if len(stack) > 1 {
			switch stack[len(stack)-2].(type) {
			case *ast.DeferStmt, *ast.GoStmt:
				reject(c, c, "in a defer or a go statement", "Make the call before each return.")
				return true
			}
		}
		for _, a := range t.inoutArgs(c) {
			if tn, _ := t.heapWriteTarget(withoutAddr(a)); tn != nil || t.stateRoot(withoutAddr(a)) != nil {
				reject(c, a, "with memory of them as an argument that it writes", "Give the call a variable of the function, and assign it after the call.")
			}
		}
		return true
	})
}

// acquiresNodes tells if the call c makes a struct new that can reach a node (acquireHavoc): a Lock,
// an RLock, or an acquire of an atomic in it. Another goroutine can have changed the nodes too, and
// they are in the state and not in the struct. So all of the state is unknown after the call, as
// after a method of the caller (issue #1922). A call of a function of another package that acquires
// counts if it gets a value that can reach a node.
func (t *translator) acquiresNodes(c *ast.CallExpr) bool {
	if len(t.markedTypes()) == 0 {
		return false
	}
	if place, _ := t.acquireHavoc(c); place != nil {
		return t.carriesNode(t.typeOf(place))
	}
	// A lib.Box[*node] with a lock: the package lib does not know that it has nodes.
	fn := t.calledFunc(c)
	return fn != nil && t.isDep(fn.Pkg()) && slices.ContainsFunc(recvArgs(t, c), func(a ast.Expr) bool { return t.carriesNode(t.typeOf(a)) }) &&
		t.acquiresGiven(fn) >= guarded
}

// trustedAcquiresNodes is acquiresNodes for the body of the trusted function fn, and for the
// functions that it calls: fn can return with the lock.
func (t *translator) trustedAcquiresNodes(fn *types.Func) bool {
	return len(t.markedTypes()) > 0 && slices.ContainsFunc(allParams(fn.Signature()), func(p *types.Var) bool { return t.carriesNode(p.Type()) }) &&
		t.acquiresGiven(fn) >= guarded
}

// unknownEffect is the effect of code that go2lean does not see: a write of all of the state.
func (t *translator) unknownEffect() *heapEffect {
	e := newHeapEffect()
	e.open = true
	for _, tn := range t.markedTypes() {
		e.write(tn, "*")
		e.allocs[tn] = true
	}
	for v := range t.stateVars {
		e.vars[v] = true
	}
	for _, p := range t.programImports() {
		m := t.depModelOfPkg(p)
		e.imports = e.imports || m.err == nil && len(m.slots) > 0
	}
	return e
}

// callEffect gives the effect of the call c on the state, or nil if it has none that go2lean
// knows.
func (t *translator) callEffect(c *ast.CallExpr) *heapEffect {
	if t.outsideCalls[c] {
		return t.unknownEffect()
	}
	if fn := t.calledFunc(c); fn != nil {
		return t.heapEff[fn.Origin()]
	}
	return nil
}

// calledName gives the name of the function that c calls, for an error about callEffect.
func (t *translator) calledName(c *ast.CallExpr) string {
	if fn := t.calledFunc(c); fn != nil {
		return fn.Name()
	}
	if fn := t.callee(c); fn != nil && fn.Pkg() == nil {
		return fn.Name() // the Error of an error
	}
	if t.callee(c) == nil {
		return types.ExprString(c.Fun) // a function value
	}
	return t.callName(c)
}
