package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// The address of a place in a node, in a //lean:trusted function (issue #1095). The
// model has no such address: a result that holds one is a copy there, and a second name
// for the place in Go. The body gets no translation, and a value can go through code
// that go2lean does not see (a function value, a container, a method that the library
// calls). So go2lean does not follow the value. The rule is:
//
//   - each address must have only uses in a list that is known to be safe (safeUse);
//   - code that go2lean does not see must not get a node, since it can take the address
//     of a place in it;
//   - if not, no value that lives after the call can hold memory of a type that the
//     address has (holdsAfter).
//
// A //lean:heap node has no memory other than the node pointers, slices and maps in its
// fields, whose elements have no memory (the check of the fields of a marked type).

// nodeUses is what a trusted function, and the code of the package that it can run,
// does with the nodes of the heap.
type nodeUses struct {
	t         *translator
	fn        *types.Func // the trusted function, or nil in sharedNode
	bodies    map[*types.Func]*bodyFlow
	safe      map[*types.Var]bool // see safeUses
	uses      bool                // the code uses a node, or gets a value that can hold one
	copied    bool                // it copies a node with memory
	converted bool                // a pointer to a node of another type, or back
	exposed   []types.Type        // the types of the addresses with an unknown use
	given     bool                // bodyFlow finds where such an address goes: see give
	unseen    string              // the code that go2lean does not see and that gets a node, or ""
	deps      bool                // the code of another package of the program is such code
	module    bool                // the code of another module is
	home      string              // in importerShares, the package that has the nodes, or ""
	wild      bool                // the code uses unsafe: a type says nothing of the memory
	method    bool                // a method value has a node: it reads the node when it runs
	// into and from have the marked types whose nodes go into an unsafe.Pointer, or come from
	// one. reflected: package reflect gets a node, and retypes: the code uses a function of
	// it that gives a pointer another type (issue #1167).
	into, from         map[*types.TypeName]bool
	reflected, retypes bool
	shares             bool                // a slice or a map of a node gets a second name
	globals            map[*types.Var]bool // the package-level variables that the code names

	// The function calls a function value with a node, and has a function value whose code
	// go2lean does not know.
	hookCall, hookValue bool
	// It calls a method that go2lean does not know, and has a value of another package that
	// can hold a node.
	foreignCall, foreignValue bool
}

func (t *translator) newNodeUses(fn *types.Func) *nodeUses {
	u := &nodeUses{t: t, fn: fn, bodies: map[*types.Func]*bodyFlow{}, safe: map[*types.Var]bool{}, globals: map[*types.Var]bool{}, into: map[*types.TypeName]bool{}, from: map[*types.TypeName]bool{}}
	for _, p := range allParams(fn.Type().(*types.Signature)) {
		typesIn(p.Type(), func(ty types.Type) {
			u.uses = u.uses || !isError(ty) && !isContext(ty) && types.IsInterface(ty)
		})
	}
	u.visit(fn)
	for a := range u.into {
		for b := range u.from {
			u.converted = u.converted || a != b
		}
	}
	// Two types that go into an unsafe.Pointer can be a copy of one pointer over the other. A
	// node goes into one inside reflect too: reflect.ValueOf(p).UnsafePointer().
	u.converted = u.converted || len(u.into) > 1 || u.reflected && (u.retypes || len(u.from) > 0) && len(t.markedTypes()) > 1
	if u.hookCall && u.hookValue {
		u.unseen = "a function value"
	}
	if u.foreignCall && u.foreignValue {
		u.unseen = "a method of another package"
	}
	return u
}

func (u *nodeUses) body(fn *types.Func) *bodyFlow {
	fn = fn.Origin()
	b, ok := u.bodies[fn]
	if !ok {
		if fd := u.t.declOf(fn); fd != nil && fd.Body != nil {
			b = u.t.newBodyFlow(fd)
		}
		u.bodies[fn] = b
	}
	return b
}

// visit looks at the body of the function fn of the package, and at each function of
// the package that the body can run: the functions that it names, and the methods that
// an interface or the library can call.
func (u *nodeUses) visit(fn *types.Func) {
	seen := map[*types.Func]bool{}
	todo := []*types.Func{fn}
	for len(todo) > 0 {
		fn := todo[0].Origin()
		todo = todo[1:]
		if seen[fn] {
			continue
		}
		seen[fn] = true
		if b := u.body(fn); b != nil {
			u.look(b, func(m *types.Func) { todo = append(todo, m) })
		}
	}
}

// look records what the body b does. It calls visit for the functions that it can run.
func (u *nodeUses) look(b *bodyFlow, visit func(*types.Func)) {
	if u.t.funcObj(b.fd) != u.fn { // else checkNodeContainers gives the error
		u.t.nodeContainerUses(b.fd.Body, false, func(ast.Expr, string) { u.shares = true })
	}
	u.lookAt(b, b.fd, visit)
}

// lookAt is look for the node root of the body b.
func (u *nodeUses) lookAt(b *bodyFlow, root ast.Node, visit func(*types.Func)) {
	t := u.t
	called := map[*ast.Ident]bool{}
	ast.Inspect(root, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok {
			if tv, ok := t.info.Types[e]; ok && tv.IsType() {
				return false
			}
			if ty := t.typeOf(e); ty != nil {
				u.uses = u.uses || t.reachesHeap(ty)
				u.foreignValue = u.foreignValue || u.isForeignType(ty) && t.carriesNode(ty)
				u.hookValue = u.hookValue || u.unknownFunc(b, e, ty)
			}
		}
		u.copied = u.copied || t.copiesValue(b, n)
		switch n := n.(type) {
		case *ast.UnaryExpr:
			if n.Op != token.AND || !t.throughNode(n.X) {
				break
			}
			if x, ok := ast.Unparen(n.X).(*ast.StarExpr); ok && t.nodePtr(t.typeOf(x.X)) {
				break // &*p is p
			}
			if !u.safeUse(b, n) {
				u.exposeAddr(b, n)
			}
			// *(&p.xs) = ys gives ys a second name.
			u.shares = u.shares || copyShares(t.typeOf(n.X))
		case *ast.SliceExpr:
			if _, ok := t.typeOf(n.X).Underlying().(*types.Array); ok && t.throughNode(n.X) && !u.safeUse(b, n) {
				u.exposeAddr(b, n)
			}
		case *ast.StarExpr:
			u.copied = u.copied || t.copiesNode(n, b.parent)
		case *ast.SelectorExpr:
			u.selector(b, n)
		case *ast.Ident:
			switch o := t.info.Uses[n].(type) {
			case *types.Var:
				if isGlobalVar(o) {
					u.globals[o] = true
				}
			case *types.Func:
				u.name(b, n, o, called[n], visit)
			}
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				var r ast.Expr
				if len(n.Lhs) == len(n.Rhs) {
					r = n.Rhs[i]
				}
				u.write(b, l, r)
			}
		case *ast.RangeStmt:
			u.write(b, n.Key, nil)
			u.write(b, n.Value, nil)
		case *ast.CompositeLit:
			ty := t.typeOf(n)
			if p, ok := ty.Underlying().(*types.Pointer); ok {
				ty = p.Elem() // []*P{{xs: ys}}
			}
			if !t.nodeStruct(ty) {
				break
			}
			for _, el := range n.Elts {
				if kv, ok := el.(*ast.KeyValueExpr); ok {
					el = kv.Value
				}
				u.shares = u.shares || mayShare(t.typeOf(el)) && !t.freshContainer(el, nil) && !(u.fn == nil && (b.newCall(el) || b.newAppend(el)))
			}
		case *ast.CallExpr:
			if id := identOf(n.Fun); id != nil {
				called[id] = true
			}
			return u.call(b, n, visit)
		}
		if e, ok := n.(ast.Expr); ok {
			u.container(b, e)
		}
		return true
	})
}

// write records a write of the value r to the place l. A slice or a map in a node must be
// new, also in a variable with a node, since *p = v puts it in a node. r is nil if it is
// not one expression.
func (u *nodeUses) write(b *bodyFlow, l, r ast.Expr) {
	t := u.t
	if l == nil {
		return
	}
	ty := t.typeOf(l)
	if ty == nil || !mayShare(ty) || !t.throughNode(l) {
		return
	}
	if !t.nodeStruct(ty) && !isTypeParam(ty) {
		u.shares = u.shares || r == nil || !t.freshContainer(r, l) && !(u.fn == nil && (b.newCall(r) || b.newAppend(r)))
		return
	}
	// *p = v
	if r != nil {
		r = ast.Unparen(r)
	}
	switch r := r.(type) {
	case *ast.CompositeLit:
		return // see look
	case *ast.Ident:
		if v, ok := t.info.Uses[r].(*types.Var); ok && b.isZero(v) {
			return
		}
	}
	u.shares = true
}

// isZero tells if v is a variable of the body with no value (var v T) and no use other
// than a read of the variable.
func (b *bodyFlow) isZero(v *types.Var) bool {
	zero := false
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if s, ok := n.(*ast.ValueSpec); ok && len(s.Values) == 0 {
			zero = zero || slices.ContainsFunc(s.Names, func(id *ast.Ident) bool { return b.t.info.Defs[id] == v })
		}
		return true
	})
	return zero && !slices.ContainsFunc(b.uses[v], func(id *ast.Ident) bool {
		as, ok := b.outer(id).(*ast.AssignStmt)
		return !ok || !slices.ContainsFunc(as.Rhs, func(r ast.Expr) bool { return ast.Unparen(r) == ast.Expr(id) })
	})
}

func (u *nodeUses) expose(ty types.Type) { u.exposed = append(u.exposed, ty) }

// exposeAddr is expose for the address e.
func (u *nodeUses) exposeAddr(b *bodyFlow, e ast.Expr) {
	u.expose(u.t.typeOf(e))
	u.give(b, b.memory(e, flowState{direct: true, whole: true}), u.t.typeOf(e))
}

// give records that bodyFlow follows an address of type ty, with the use use in b, to a
// value that lives after the call, or to a goroutine that does. The error then says more.
func (u *nodeUses) give(b *bodyFlow, use memUse, ty types.Type) {
	t := u.t
	if u.fn == nil {
		return // sharedNode
	}
	u.given = u.given || use&(usedResult|usedHidden|opaqueResult|usedLater) != 0 ||
		use&usedKeep != 0 && t.keepsShared(u.fn.Type().(*types.Signature), types.NewVar(b.fd.Pos(), t.pkg, "", ty)) != ""
}

// container records a slice or a map of a node that gets a second name. For the trusted
// function and the functions that it calls, checkNodeContainers gives an error too.
func (u *nodeUses) container(b *bodyFlow, e ast.Expr) {
	t := u.t
	ty := t.typeOf(e)
	switch x := e.(type) {
	case *ast.SelectorExpr, *ast.IndexExpr:
	case *ast.SliceExpr:
		if _, ok := t.typeOf(x.X).Underlying().(*types.Array); ok {
			return // see look
		}
	default:
		return // *p: see copiesNode
	}
	if ty == nil || !mayShare(ty) || !t.throughNode(e) {
		return
	}
	switch p := b.outer(e).(type) {
	case *ast.AssignStmt:
		if slices.ContainsFunc(p.Lhs, func(l ast.Expr) bool { return ast.Unparen(l) == e }) {
			return // see write
		}
	case *ast.RangeStmt:
		if ast.Unparen(p.X) != e {
			return
		}
	}
	if !u.safePlace(b, e) && !(u.fn == nil && b.onlyRead(e)) {
		u.expose(ty)
	}
}

// selector records what a method in the selector e does with its receiver.
func (u *nodeUses) selector(b *bodyFlow, e *ast.SelectorExpr) {
	t := u.t
	s := t.info.Selections[e]
	if s == nil || s.Kind() == types.FieldVal || types.IsInterface(s.Recv()) || isTypeParam(s.Recv()) {
		return
	}
	if s.Kind() == types.MethodExpr { // (*P).val
		recv := s.Obj().Type().(*types.Signature).Recv().Type()
		u.copied = u.copied || t.nodePtr(s.Recv()) && mayShare(recv)
		return
	}
	call, ok := b.outer(e).(*ast.CallExpr)
	isCall := ok && ast.Unparen(call.Fun) == ast.Expr(e)
	if ty := t.typeOf(e.X); !isCall && t.reachesNode(ty) {
		u.method = true // f := w.get
	}
	recv := s.Obj().Type().(*types.Signature).Recv().Type()
	_, wantsPtr := types.Unalias(recv).(*types.Pointer)
	ptr, node := t.steps(e.X, s)
	switch {
	case wantsPtr && !ptr && node:
		// p.c.inc() is (&p.c).inc()
		if !isCall || !u.safeArg(b, call, e.X, recv) {
			u.expose(recv)
			u.give(b, t.paramUse(s.Obj().(*types.Func), 0), recv)
		}
	case !wantsPtr && node && mayShare(recv):
		u.copied = true
	}
}

// markedIn adds to out the marked types whose nodes a value of type ty can reach. An
// interface can have a node of each type of the package.
func (t *translator) markedIn(ty types.Type, out map[*types.TypeName]bool) {
	typesIn(ty, func(ty types.Type) {
		if n := heapNamed(ty); n != nil {
			out[n.Obj()] = true
		}
		if types.IsInterface(ty) && !isError(ty) {
			for _, n := range t.markedTypes() {
				out[n] = true
			}
		}
	})
}

// name records the use of the function fn by its name.
func (u *nodeUses) name(b *bodyFlow, id *ast.Ident, fn *types.Func, called bool, visit func(*types.Func)) {
	t := u.t
	sig := fn.Type().(*types.Signature)
	u.retypes = u.retypes || fn.Pkg() != nil && fn.Pkg().Path() == "reflect" && slices.Contains([]string{"Convert", "NewAt", "SliceAt"}, fn.Name())
	if r := sig.Recv(); r != nil && types.IsInterface(r.Type()) {
		u.foreignCall = true
		for _, m := range t.namedMethods(fn.Name()) {
			if m.Pkg() == t.pkg {
				visit(m)
			} else if t.carriesNode(m.Type().(*types.Signature).Recv().Type()) {
				u.gives(m, "a method of another package")
			}
		}
		return
	}
	switch {
	case fn.Pkg() == t.pkg:
		visit(fn)
	case !called && fn.Pkg() != nil && !u.isForeign(fn.Pkg()):
		// f := reflect.ValueOf
		var tys []types.Type
		for _, p := range allParams(sig) {
			tys = append(tys, p.Type())
		}
		u.std(fn, tys, slices.ContainsFunc(tys, t.carriesNode), visit)
	case !called && u.isForeign(fn.Pkg()) && slices.ContainsFunc(allParams(sig), func(p *types.Var) bool { return t.carriesNode(p.Type()) }):
		u.gives(fn, "a function of another package")
	}
}

// gives records that the function fn, whose code go2lean does not see, gets a node.
func (u *nodeUses) gives(fn *types.Func, what string) {
	if u.home != "" && fn != nil && (fn.Pkg().Path() == u.home ||
		!takesAny(fn) && slices.ContainsFunc(u.t.importsOf(fn.Pkg()), func(p *types.Package) bool { return p.Path() == u.home })) {
		return // that package has the same check, for the code that names a node
	}
	u.unseen = what
	if fn != nil {
		u.deps = u.deps || u.t.isDep(fn.Pkg())
		u.module = u.module || u.t.otherModule(fn.Pkg())
	}
}

// call records what the call c does with a node in its arguments. It is false if the
// call does not run them.
func (u *nodeUses) call(b *bodyFlow, c *ast.CallExpr, visit func(*types.Func)) bool {
	t := u.t
	fun := ast.Unparen(c.Fun)
	if t.info.Types[fun].IsType() {
		// (*Z)(p) for a type Z with the same fields: the model has no such second name,
		// also if both types are marked. The effects of the function do not have a write
		// through a pointer to a node that comes from another type.
		from, ok1 := t.typeOf(c.Args[0]).Underlying().(*types.Pointer)
		to, ok2 := t.typeOf(c).Underlying().(*types.Pointer)
		if ok1 && ok2 && !types.Identical(from.Elem(), to.Elem()) && t.nodePtr(from) &&
			(isHeapPtr(to) || !u.safeUse(b, c)) {
			u.converted = true
		}
		if isUnsafePointer(t.typeOf(c)) {
			t.markedIn(t.typeOf(c.Args[0]), u.into)
		} else if isUnsafePointer(t.typeOf(c.Args[0])) {
			t.markedIn(t.typeOf(c), u.from)
			u.retypes = true // *(*unsafe.Pointer)(q) = x is of no marked type
		}
		if k, ok := t.typeOf(c).Underlying().(*types.Basic); ok && (k.Kind() == types.UnsafePointer || k.Kind() == types.Uintptr) {
			u.wild = true
			if t.reachesNode(t.typeOf(c.Args[0])) && !u.safeUse(b, c) {
				u.expose(t.typeOf(c.Args[0]))
			}
		}
		return true
	}
	if o, ok := t.info.Uses[identOf(fun)].(*types.Builtin); ok {
		if o.Pkg() == nil {
			return true
		}
		// The package unsafe.
		switch o.Name() {
		case "Sizeof", "Alignof", "Offsetof":
			return false
		}
		u.wild = true
		if slices.ContainsFunc(c.Args, func(a ast.Expr) bool { return t.nodePtr(t.typeOf(a)) }) && !u.safeUse(b, c) {
			u.expose(t.typeOf(c.Args[0]))
		}
		return true
	}
	if _, ok := fun.(*ast.FuncLit); ok {
		return true
	}
	args := c.Args
	if sel, ok := fun.(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil && t.info.Selections[sel].Kind() == types.MethodVal {
		args = append([]ast.Expr{sel.X}, args...)
	}
	gets := slices.ContainsFunc(args, func(a ast.Expr) bool { return t.carriesNode(t.typeOf(a)) })
	fn, _ := t.info.Uses[identOf(fun)].(*types.Func)
	switch {
	case fn == nil:
		u.hookCall = u.hookCall || slices.ContainsFunc(c.Args, func(a ast.Expr) bool { return t.carriesNode(t.typeOf(a)) })
	case fn.Pkg() == nil: // error.Error
	case fn.Pkg() == t.pkg:
		if r := fn.Type().(*types.Signature).Recv(); gets && u.body(fn) == nil && (r == nil || !types.IsInterface(r.Type())) {
			u.gives(fn, "a function with no Go body")
		}
	case u.isForeign(fn.Pkg()):
		if gets {
			u.gives(fn, "a function of another package")
		}
	default:
		var tys []types.Type
		for _, a := range args {
			tys = append(tys, t.typeOf(a))
		}
		u.std(fn, tys, gets, visit)
	}
	return true
}

// std records what the function fn of the standard library does with a node in its
// arguments: it can call the methods of a value, also with the address of a field of a
// node, and it takes the address of a place in a node only with reflect.
func (u *nodeUses) std(fn *types.Func, args []types.Type, gets bool, visit func(*types.Func)) {
	t := u.t
	if gets {
		switch fn.Pkg().Path() {
		case "reflect":
			// A method of a reflect.Value has the node only if a function got it.
			if fn.Type().(*types.Signature).Recv() == nil && !slices.Contains([]string{"DeepEqual", "TypeOf"}, fn.Name()) {
				u.gives(nil, "the package reflect")
				u.reflected = true
			}
		case "text/template", "html/template":
			u.gives(nil, "a template")
		case "context":
			if fn.Name() == "WithValue" {
				u.gives(nil, "a context")
			}
		}
	}
	method := func(m *types.Func) {
		if m.Pkg() != t.pkg {
			if t.carriesNode(m.Type().(*types.Signature).Recv().Type()) {
				u.gives(m, "a method of another package")
			}
			// go2lean does not see if it keeps its input in the field (issue #1165).
			p, ok := types.Unalias(m.Type().(*types.Signature).Recv().Type()).(*types.Pointer)
			u.shares = u.shares || gets && ok && !t.isStd(m) && t.inNode(p) && copyShares(p.Elem())
			return
		}
		visit(m)
		// The library gives the method the address of a field, or a copy of the field.
		recv := m.Type().(*types.Signature).Recv().Type()
		if !gets || isHeapPtr(recv) || !t.inNode(recv) || u.paramSafe(m, 0) {
			return
		}
		if p, ok := types.Unalias(recv).(*types.Pointer); ok {
			u.expose(recv)
			u.shares = u.shares || copyShares(p.Elem()) && u.keepsIn(m)
		} else if copyShares(recv) {
			u.shares = true
		}
	}
	for _, ty := range args {
		if ty == nil {
			continue
		}
		t.dynMethods(ty, method)
		typesIn(ty, func(ty types.Type) {
			if !isTypeParam(ty) && !types.IsInterface(ty) || isContext(ty) {
				return
			}
			u.foreignCall = u.foreignCall || !isError(ty)
			for _, m := range t.allMethods() {
				if !isError(ty) || t.isErrorType(m.Type().(*types.Signature).Recv().Type()) {
					method(m)
				}
			}
		})
	}
}

// keepsIn tells if the method m can put memory of other code in its receiver, a pointer:
// UnmarshalJSON can keep its input, which the library got from the caller (issue #1165). It
// puts none there if it keeps none of its parameters, reads no package-level variable with
// memory, and runs no other code of the program. The library can run a method of a value that
// it gets, also later and in an interface. So the body must not have a value of another type
// of the program with a method, nor an interface other than an error.
func (u *nodeUses) keepsIn(m *types.Func) bool {
	t := u.t
	b := u.body(m)
	if b == nil {
		return true
	}
	ps := allParams(m.Type().(*types.Signature))
	for i, p := range ps {
		if i == 0 {
			continue
		}
		reads := usedWrite | usedHeld
		if sl, ok := p.Type().Underlying().(*types.Slice); ok && !mayShare(sl.Elem()) {
			reads |= usedAway | opaqueWrite // of the elements, which hold no memory
		}
		if t.paramUse(m, i)&^(reads|usedHook) != 0 {
			return true
		}
	}
	self := elemOf(ps[0].Type())
	hidden := func(ty types.Type) (found bool) {
		typesIn(ty, func(ty types.Type) {
			n, ok := ty.(*types.Named)
			found = found || types.IsInterface(ty) && !isError(ty) || ok && !types.Identical(n, self) &&
				n.Obj().Pkg() != nil && !isStdPath(n.Obj().Pkg().Path()) && types.NewMethodSet(types.NewPointer(n)).Len() > 0
		})
		return found
	}
	keeps := false
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok {
			if tv, ok := t.info.Types[e]; ok && (tv.IsType() || tv.IsValue()) {
				if _, isFunc := tv.Type.Underlying().(*types.Signature); !isFunc && hidden(tv.Type) {
					keeps = true
				}
			}
		}
		switch n := n.(type) {
		case *ast.GoStmt, *ast.FuncLit:
			keeps = true
		case *ast.CallExpr:
			tv := t.info.Types[n.Fun]
			if tv.IsType() || tv.IsBuiltin() {
				break
			}
			// flag.Args gives each caller the same slice.
			fn := t.callee(n)
			keeps = keeps || fn == nil || !t.isStd(fn) || fn.Pkg().Path() == "flag"
			for _, a := range n.Args {
				t.dynMethods(t.typeOf(a), func(m *types.Func) { keeps = keeps || !t.isStd(m) })
			}
		case *ast.Ident:
			switch o := t.info.Uses[n].(type) {
			case *types.Var:
				keeps = keeps || isGlobalVar(o) && holdsVisible(o.Type())
			case *types.Func:
				keeps = keeps || !t.isStd(o)
			}
		}
		return !keeps
	})
	return keeps
}

// isForeign tells if go2lean does not see the code of p, and p is not in the standard
// library.
func (u *nodeUses) isForeign(p *types.Package) bool {
	return p != nil && p != u.t.pkg && (u.t.isDep(p) || u.t.otherModule(p))
}

// isForeignType tells if ty, or a pointer to it, is a type with a name of another
// package, not of the standard library.
func (u *nodeUses) isForeignType(ty types.Type) bool {
	if p, ok := types.Unalias(ty).(*types.Pointer); ok {
		ty = p.Elem()
	}
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && !types.IsInterface(ty) && u.isForeign(n.Obj().Pkg())
}

// unknownFunc tells if e gives a function value that can get a node and whose code the
// body does not show: a function in a parameter of the trusted function, in a
// package-level variable or a field, or from a call. A local variable has a value that
// another expression gives.
func (u *nodeUses) unknownFunc(b *bodyFlow, e ast.Expr, ty types.Type) bool {
	t := u.t
	switch e := e.(type) {
	case *ast.Ident:
		v, ok := t.info.Uses[e].(*types.Var)
		if !ok || !isGlobalVar(v) && !(t.funcObj(b.fd) == u.fn && slices.Contains(allParams(u.fn.Type().(*types.Signature)), v)) {
			return false
		}
	case *ast.CallExpr, *ast.TypeAssertExpr:
	case *ast.SelectorExpr:
		if _, ok := t.info.Uses[e.Sel].(*types.Func); ok {
			return false
		}
	default:
		return false
	}
	found := false
	typesIn(ty, func(ty types.Type) {
		if sig, ok := ty.Underlying().(*types.Signature); ok && !isTypeParam(ty) {
			found = found || slices.ContainsFunc(allParams(sig), func(p *types.Var) bool { return t.carriesNode(p.Type()) })
		}
	})
	return found
}

// hasNodes tells if the package, or one of the program that it imports, has a type with
// //lean:heap.
func (t *translator) hasNodes() bool {
	return len(t.heapStores) > 0 || slices.ContainsFunc(t.programImports(), func(p *types.Package) bool {
		return slices.ContainsFunc(p.Scope().Names(), func(n string) bool {
			tn, ok := p.Scope().Lookup(n).(*types.TypeName)
			return ok && heapNamed(tn.Type()) != nil
		})
	})
}

// nodePtr tells if ty is a pointer to a node, or can be one in an instance of a generic
// function. A pointer to a type with the same fields is one, since a pointer to a node
// can be converted to it.
func (t *translator) nodePtr(ty types.Type) bool {
	if ty == nil {
		return false
	}
	if isHeapPtr(ty) {
		return true
	}
	if tp, ok := types.Unalias(ty).(*types.TypeParam); ok {
		// PT interface{ *T; … }
		found := false
		if u, ok := tp.Constraint().Underlying().(*types.Interface); ok {
			for i := range u.NumEmbeddeds() {
				terms := []types.Type{u.EmbeddedType(i)}
				if un, ok := u.EmbeddedType(i).(*types.Union); ok {
					terms = nil
					for j := range un.Len() {
						terms = append(terms, un.Term(j).Type())
					}
				}
				for _, ty := range terms {
					_, ok := ty.Underlying().(*types.Pointer)
					found = found || ok
				}
			}
		}
		return found
	}
	p, ok := ty.Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	if isTypeParam(p.Elem()) || heapNamed(p.Elem()) != nil {
		return true
	}
	for _, tn := range t.markedTypes() {
		if types.IdenticalIgnoreTags(p.Elem().Underlying(), tn.Type().Underlying()) {
			return true
		}
	}
	return false
}

// reachesHeap tells if a value of type ty has a pointer to a marked type, not in an
// interface.
func (t *translator) reachesHeap(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		p, ok := ty.Underlying().(*types.Pointer)
		found = found || ok && !isTypeParam(p.Elem()) && t.nodePtr(ty)
	})
	return found
}

// reachesNode tells if a value of type ty has a pointer to a node, not in an interface.
func (t *translator) reachesNode(ty types.Type) (found bool) {
	if ty != nil {
		typesIn(ty, func(ty types.Type) { found = found || t.nodePtr(ty) })
	}
	return found
}

// carriesNode tells if code that gets a value of type ty can get a node from it. An error
// can have one if an error type of the program does.
func (t *translator) carriesNode(ty types.Type) (found bool) {
	if ty == nil || isContext(ty) {
		return false // context.WithValue: see std
	}
	typesIn(ty, func(ty types.Type) {
		switch u := ty.Underlying().(type) {
		case *types.Interface:
			if isError(ty) {
				found = found || t.errorHasNode()
			} else {
				found = found || !isContext(ty)
			}
		case *types.Basic:
			found = found || u.Kind() == types.UnsafePointer
		case *types.Signature:
			// The function can give the node, or give it to a function that it gets.
			for _, vs := range []*types.Tuple{u.Params(), u.Results()} {
				for v := range vs.Variables() {
					found = found || t.reachesNode(v.Type()) || types.IsInterface(v.Type()) && !isError(v.Type())
				}
			}
		default:
			found = found || t.nodePtr(ty)
		}
	})
	return found
}

// errorHasNode tells if a type of an error in the package has a pointer to a node.
func (t *translator) errorHasNode() (found bool) {
	for _, o := range t.info.Defs {
		if tn, ok := o.(*types.TypeName); ok && !found && !types.IsInterface(tn.Type()) && t.isErrorType(tn.Type()) {
			typesIn(tn.Type(), func(ty types.Type) {
				found = found || t.nodePtr(ty) || types.IsInterface(ty) && !isError(ty)
			})
		}
	}
	return found
}

// nodeStruct tells if ty is the type of a node, or can be converted to one.
func (t *translator) nodeStruct(ty types.Type) bool {
	return ty != nil && !isTypeParam(ty) && t.nodePtr(types.NewPointer(ty))
}

// nodeHoldsMemory tells if a node can have a slice or a map.
func (t *translator) nodeHoldsMemory() bool {
	for _, p := range append(t.programImports(), t.pkg) {
		for _, n := range p.Scope().Names() {
			tn, ok := p.Scope().Lookup(n).(*types.TypeName)
			if ok && heapNamed(tn.Type()) != nil && mayShare(tn.Type()) {
				return true
			}
		}
	}
	return false
}

// inNode tells if a field of a node has the type ty in it, or ty is a pointer to such a
// type.
func (t *translator) inNode(ty types.Type) (found bool) {
	if p, ok := types.Unalias(ty).(*types.Pointer); ok {
		ty = p.Elem()
	}
	for _, tn := range t.markedTypes() {
		typesIn(tn.Type(), func(f types.Type) { found = found || types.Identical(f, ty) })
	}
	return found
}

// throughNode is throughHeap with each pointer of nodePtr, and with the steps of a
// promoted field. A slice or a map in a variable with a node is also in a node, since the
// variable gets its value from a node or gives it to one.
func (t *translator) throughNode(l ast.Expr) bool {
	for {
		switch x := ast.Unparen(l).(type) {
		case *ast.SelectorExpr:
			s := t.info.Selections[x]
			if s == nil || s.Kind() != types.FieldVal {
				return false
			}
			if _, node := t.steps(x.X, s); node {
				return true
			}
			// var v P; v.xs = ys; *p = v
			if t.nodeStruct(t.typeOf(x.X)) && mayShare(t.typeOf(x)) {
				return true
			}
			l = x.X
		case *ast.IndexExpr:
			l = x.X
		case *ast.SliceExpr:
			l = x.X
		case *ast.StarExpr:
			if t.nodePtr(t.typeOf(x.X)) {
				return true
			}
			l = x.X
		default:
			return false
		}
	}
}

// steps follows the fields of the selection s of x, without the last one. ptr tells if
// they end in a pointer. node tells if the value is a node, or in one.
func (t *translator) steps(x ast.Expr, s *types.Selection) (ptr, node bool) {
	ty := t.typeOf(x)
	node = t.throughNode(x)
	at := func(ty types.Type) {
		_, ptr = ty.Underlying().(*types.Pointer)
		if ptr {
			node = t.nodePtr(ty)
		}
	}
	at(ty)
	for _, i := range s.Index()[:len(s.Index())-1] {
		if p, ok := ty.Underlying().(*types.Pointer); ok {
			ty = p.Elem()
		}
		st, ok := ty.Underlying().(*types.Struct)
		if !ok {
			return ptr, true
		}
		ty = st.Field(i).Type()
		at(ty)
	}
	return ptr, node
}

// outer gives the node around e, without parentheses.
func (b *bodyFlow) outer(e ast.Node) ast.Node {
	p := b.parent[e]
	for {
		if _, ok := p.(*ast.ParenExpr); !ok {
			return p
		}
		p = b.parent[p]
	}
}

// safeUse tells if the code around e, an address in a node, only reads or writes the
// memory there: no other value gets the address, except a local variable with only such
// uses. A use that is not in this list is not safe.
func (u *nodeUses) safeUse(b *bodyFlow, e ast.Expr) bool {
	t := u.t
	e = ast.Unparen(e)
	is := func(x ast.Expr) bool { return x != nil && ast.Unparen(x) == e }
	switch p := b.outer(e).(type) {
	case *ast.ExprStmt:
		return true
	case *ast.StarExpr:
		return u.safePlace(b, p)
	case *ast.IndexExpr:
		return is(p.X) && u.safePlace(b, p)
	case *ast.SelectorExpr:
		if s := t.info.Selections[p]; s == nil || s.Kind() != types.FieldVal {
			c, ok := b.outer(p).(*ast.CallExpr)
			if !ok || s == nil || ast.Unparen(c.Fun) != ast.Expr(p) {
				return false
			}
			recv := s.Obj().Type().(*types.Signature).Recv().Type()
			if _, ok := types.Unalias(recv).(*types.Pointer); !ok {
				return !types.IsInterface(recv) && !copyShares(recv)
			}
			return u.safeArg(b, c, p.X, recv)
		}
		return u.safePlace(b, p)
	case *ast.SliceExpr:
		return is(p.X) && u.safeUse(b, p)
	case *ast.BinaryExpr:
		return p.Op == token.EQL || p.Op == token.NEQ || u.safeUse(b, p)
	case *ast.TypeAssertExpr:
		return p.Type != nil && u.safeUse(b, p)
	case *ast.RangeStmt:
		return is(p.X) && !copyShares(elemOf(t.typeOf(e)))
	case *ast.AssignStmt:
		for i, r := range p.Rhs {
			if is(r) {
				return i < len(p.Lhs) && u.safeVar(b, p.Lhs[i])
			}
		}
		id, ok := e.(*ast.Ident) // x = nil
		return ok && slices.ContainsFunc(p.Lhs, func(l ast.Expr) bool { return ast.Unparen(l) == ast.Expr(id) })
	case *ast.ValueSpec:
		for i, r := range p.Values {
			if is(r) {
				return i < len(p.Names) && u.safeVar(b, p.Names[i])
			}
		}
	case *ast.CallExpr:
		return u.safeCall(b, p, e)
	}
	return false
}

// safePlace is safeUse for a place that code reaches through such an address: a read of
// a value with no memory, or a write.
func (u *nodeUses) safePlace(b *bodyFlow, e ast.Expr) bool {
	t := u.t
	e = ast.Unparen(e)
	ty := t.typeOf(e)
	if ty == nil {
		return false
	}
	is := func(x ast.Expr) bool { return x != nil && ast.Unparen(x) == e }
	_, isArray := ty.Underlying().(*types.Array)
	switch p := b.outer(e).(type) {
	case *ast.SelectorExpr:
		s := t.info.Selections[p]
		if s == nil {
			return false
		}
		if s.Kind() == types.FieldVal {
			return u.safePlace(b, p)
		}
		// selector looks at a method of a place in a node.
		recv := s.Obj().Type().(*types.Signature).Recv().Type()
		if _, ok := types.Unalias(recv).(*types.Pointer); !ok || t.nodePtr(ty) {
			return !copyShares(ty)
		}
		c, ok := b.outer(p).(*ast.CallExpr)
		return ok && ast.Unparen(c.Fun) == ast.Expr(p) && u.safeArg(b, c, p.X, recv)
	case *ast.IndexExpr:
		if is(p.X) {
			return u.safePlace(b, p)
		}
	case *ast.SliceExpr:
		return isArray && is(p.X) && u.safeUse(b, p)
	case *ast.UnaryExpr:
		if p.Op == token.AND {
			return u.safeUse(b, p)
		}
	case *ast.IncDecStmt:
		return true
	case *ast.RangeStmt:
		return is(p.X) && !copyShares(elemOf(ty)) || !copyShares(ty)
	case *ast.BinaryExpr:
		if isNil(t.info, p.X) || isNil(t.info, p.Y) {
			return true
		}
	case *ast.CallExpr:
		if copyShares(ty) {
			if o, ok := t.info.Uses[identOf(p.Fun)].(*types.Builtin); ok && o.Name() == "append" && is(p.Args[0]) {
				as, ok := b.outer(p).(*ast.AssignStmt)
				return ok && len(as.Lhs) == 1 && sameExpr(as.Lhs[0], e)
			}
			return u.safeCall(b, p, e)
		}
	}
	return !copyShares(ty)
}

// copyShares tells if a copy of a value of type ty has memory of the value model, or a
// function.
func copyShares(ty types.Type) (found bool) {
	if ty == nil {
		return true
	}
	if isHeapPtr(ty) {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer || u.Kind() == types.Uintptr
	case *types.Array:
		return copyShares(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			found = found || copyShares(f.Type())
		}
		return found
	}
	return true
}

// elemOf gives the type of the elements of a slice, a map, an array or what a pointer
// points to, or nil. The keys of a map have no memory in a node.
func elemOf(ty types.Type) types.Type {
	if ty == nil {
		return nil
	}
	switch u := ty.Underlying().(type) {
	case *types.Slice:
		return u.Elem()
	case *types.Map:
		return u.Elem()
	case *types.Array:
		return u.Elem()
	case *types.Pointer:
		if a, ok := u.Elem().Underlying().(*types.Array); ok {
			return a.Elem()
		}
		return u.Elem()
	}
	return nil
}

// safeVar tells if l is a local variable with only safe uses. A function literal can run
// after the function returns, so a use in one is not safe.
func (u *nodeUses) safeVar(b *bodyFlow, l ast.Expr) bool {
	id, ok := ast.Unparen(l).(*ast.Ident)
	if !ok {
		return false
	}
	if id.Name == "_" {
		return true
	}
	v, ok := u.t.info.ObjectOf(id).(*types.Var)
	if !ok || isGlobalVar(v) || v.Pos() < b.fd.Body.Pos() || v.Pos() >= b.fd.Body.End() {
		return false
	}
	return u.safeUses(b, v)
}

// safeUses tells if each use of the variable v in b is safe.
func (u *nodeUses) safeUses(b *bodyFlow, v *types.Var) bool {
	if safe, ok := u.safe[v]; ok {
		return safe
	}
	u.safe[v] = true // for x = x[1:]
	safe := true
	for _, id := range b.uses[v] {
		for p := b.parent[id]; p != nil; p = b.parent[p] {
			if lit, ok := p.(*ast.FuncLit); ok && (v.Pos() < lit.Pos() || v.Pos() >= lit.End()) {
				safe = false
			}
		}
		if !safe || !u.safeUse(b, id) {
			// Other variables can be safe only because v was.
			maps.DeleteFunc(u.safe, func(_ *types.Var, safe bool) bool { return safe })
			u.safe[v] = false
			return false
		}
	}
	return true
}

// paramSafe tells if the function fn of the package has only safe uses of its parameter
// i. The receiver is the first one.
func (u *nodeUses) paramSafe(fn *types.Func, i int) bool {
	fn = fn.Origin()
	b := u.body(fn)
	sig := fn.Type().(*types.Signature)
	ps := allParams(sig)
	if b == nil || i >= len(ps) || sig.Variadic() && i == len(ps)-1 {
		return false
	}
	return u.safeUses(b, ps[i])
}

// safeArg tells if the call c has only safe uses of e, its receiver, of type
// recv.
func (u *nodeUses) safeArg(b *bodyFlow, c *ast.CallExpr, e ast.Expr, recv types.Type) bool {
	fn := u.t.callee(c)
	if _, ok := b.outer(c).(*ast.GoStmt); ok || fn == nil {
		return false
	}
	if fn.Pkg() == u.t.pkg {
		return u.paramSafe(fn, 0)
	}
	return !u.isForeign(fn.Pkg()) && fn.Pkg() != nil && u.stdSafe(c, fn, recv, true)
}

// safeCall is safeUse for the argument e of the call c.
func (u *nodeUses) safeCall(b *bodyFlow, c *ast.CallExpr, e ast.Expr) bool {
	t := u.t
	i := slices.IndexFunc(c.Args, func(a ast.Expr) bool { return ast.Unparen(a) == e })
	if i < 0 {
		return false
	}
	flat := !copyShares(elemOf(t.typeOf(e)))
	if t.info.Types[c.Fun].IsType() {
		if _, ok := t.typeOf(c).Underlying().(*types.Pointer); !ok && !copyShares(t.typeOf(c)) {
			return true // string(p.b[:])
		}
		return u.safeUse(b, c) // also (*P2)(&p.c)
	}
	if _, ok := b.outer(c).(*ast.GoStmt); ok {
		return false
	}
	if o, ok := t.info.Uses[identOf(c.Fun)].(*types.Builtin); ok {
		switch o.Name() {
		case "len", "cap", "clear", "delete":
			return true
		case "copy":
			return flat
		case "append":
			return i > 0 && c.Ellipsis.IsValid() && flat || i == 0 && u.safeUse(b, c)
		}
		return o.Pkg() != nil && u.safeUse(b, c) // unsafe.Add
	}
	if lit, ok := ast.Unparen(c.Fun).(*ast.FuncLit); ok {
		sig := t.typeOf(lit).Underlying().(*types.Signature)
		return i < sig.Params().Len() && !sig.Variadic() && u.safeUses(b, sig.Params().At(i))
	}
	fn := t.callee(c)
	switch {
	case fn == nil || fn.Pkg() == nil || u.isForeign(fn.Pkg()):
		return false
	case fn.Type().(*types.Signature).Recv() != nil && types.IsInterface(fn.Type().(*types.Signature).Recv().Type()):
		return false
	case fn.Pkg() == t.pkg:
		if fn.Type().(*types.Signature).Recv() != nil {
			i++
		}
		return u.paramSafe(fn, i)
	}
	return u.stdSafe(c, fn, t.typeOf(e), false)
}

// The packages of the standard library whose functions keep no slice and no pointer that
// they get, if they are not in keepsArgs and have no result with memory.
var readsOnly = []string{"slices", "sort", "maps", "strings", "bytes", "strconv", "unicode/utf8", "crypto/md5", "crypto/sha1",
	"crypto/sha256", "crypto/sha512", "encoding/hex", "encoding/base64", "encoding/binary", "sync", "sync/atomic"}

// The functions of the standard library that write a value to the address that they get, or
// read the value there.
var readsPlace = []string{"encoding/json.Unmarshal", "encoding/json.Decoder.Decode", "encoding/xml.Unmarshal", "encoding/xml.Decoder.Decode",
	"encoding/gob.Decoder.Decode", "encoding/binary.Read", "database/sql.Row.Scan", "database/sql.Rows.Scan", "reflect.DeepEqual",
	"fmt.Scan", "fmt.Scanf", "fmt.Scanln", "fmt.Sscan", "fmt.Sscanf", "fmt.Sscanln", "fmt.Fscan", "fmt.Fscanf", "fmt.Fscanln",
	"fmt.Print", "fmt.Printf", "fmt.Println", "fmt.Sprint", "fmt.Sprintf", "fmt.Sprintln", "fmt.Fprint", "fmt.Fprintf", "fmt.Fprintln"}

// The functions of the standard library with a new slice or map as the result.
var copies = []string{"slices.Clone", "slices.Sorted", "slices.Repeat", "maps.Clone", "bytes.Clone"}

// stdSafe tells if the function fn of the standard library, in the call c, only reads or
// writes the memory of an argument of type ty.
func (u *nodeUses) stdSafe(c *ast.CallExpr, fn *types.Func, ty types.Type, isRecv bool) bool {
	t := u.t
	fn = fn.Origin()
	path, key := fn.Pkg().Path(), fn.Pkg().Path()+"."+funcKey(fn)
	sig := fn.Type().(*types.Signature)
	// The function can call a method of the argument (byX(p.a[:]) for sort.Sort).
	safe := true
	t.dynMethods(ty, func(m *types.Func) { safe = safe && m.Pkg() == t.pkg && u.paramSafe(m, 0) })
	typesIn(ty, func(ty types.Type) { safe = safe && (isRecv || !types.IsInterface(ty) && !isTypeParam(ty)) })
	if !safe {
		return false
	}
	if slices.Contains(readsPlace, key) {
		// The function can also give the data of a slice to a method of another argument:
		// json.Unmarshal(p.b[:], x) calls x.UnmarshalJSON.
		if _, ok := ty.Underlying().(*types.Pointer); !ok {
			for _, a := range c.Args {
				typesIn(t.typeOf(a), func(ty types.Type) { safe = safe && !types.IsInterface(ty) && !isTypeParam(ty) })
				t.dynMethods(t.typeOf(a), func(*types.Func) { safe = false })
			}
		}
		return safe && !isRecv
	}
	if !isRecv && sig.Recv() != nil && !strings.HasPrefix(path, "encoding/") {
		return false // bytes.Reader.Reset
	}
	flat := isRecv || !copyShares(elemOf(ty))
	if slices.Contains(copies, key) {
		return flat
	}
	if !flat || !slices.Contains(readsOnly, path) || t.keepsArgs(fn) && path != "sync/atomic" || t.runsLater(fn) {
		return false
	}
	switch path {
	case "sync":
		if name, _, _ := strings.Cut(funcKey(fn), "."); !isRecv || !slices.Contains([]string{"Mutex", "RWMutex", "WaitGroup", "Once"}, name) {
			return false
		}
	case "sync/atomic":
		if name := funcKey(fn); strings.Contains(name, "Pointer") || strings.HasPrefix(name, "Value.") {
			return false
		}
	}
	for p := range sig.Params().Variables() {
		if u, ok := p.Type().Underlying().(*types.Interface); ok && !isTypeParam(p.Type()) && u.NumMethods() > 0 && path != "sort" {
			return false // an io.Writer can keep what it gets
		}
	}
	res := t.typeOf(c)
	for i := range resultCount(res) {
		if r := resultType(res, i); !isError(r) && copyShares(r) {
			return false
		}
	}
	return true
}

// holdsAfter tells if a value that lives after a call of the function can hold memory
// of the kind in uses: a result, or a place in a parameter or in a package-level variable.
func (u *nodeUses) holdsAfter() bool {
	t := u.t
	if u.unseen != "" && t.nodeHoldsMemory() {
		return true // the code can put a slice in the node, or give it the slice of another one
	}
	if len(u.exposed) > 0 && u.wild {
		return true // the address can be in a node, or be a pointer to a node
	}
	if slices.ContainsFunc(u.exposed, t.nodePtr) {
		return true // (*P2)(&p.c)
	}
	var srcs []memShape
	for _, ty := range u.exposed {
		srcs = append(srcs, t.memPlaces(ty))
	}
	all := u.wild && len(u.exposed) > 0 || u.unseen != ""
	errs := t.errorsMade() || u.module
	holds := func(ty types.Type, all bool) bool {
		if u.wild && all {
			// unsafe.String
			found := false
			typesIn(ty, func(ty types.Type) {
				b, ok := ty.Underlying().(*types.Basic)
				found = found || ok && b.Info()&types.IsString != 0
			})
			if found {
				return true
			}
		}
		s := t.memPlaces(types.NewPointer(ty))
		if slices.ContainsFunc(s.slots, func(s memSlot) bool { return isError(s.ty) && errs }) && (all || len(srcs) > 0) {
			return true
		}
		s.slots = slices.DeleteFunc(s.slots, func(s memSlot) bool { return isError(s.ty) })
		if u.method && slices.ContainsFunc(s.slots, func(s memSlot) bool {
			_, ok := s.ty.Underlying().(*types.Signature)
			return ok || types.IsInterface(s.ty)
		}) {
			return true
		}
		return all && len(s.slots) > 0 || slices.ContainsFunc(srcs, s.takes)
	}
	sig := u.fn.Type().(*types.Signature)
	for r := range sig.Results().Variables() {
		if holds(r.Type(), all) {
			return true
		}
	}
	for _, p := range allParams(sig) {
		if isHeapPtr(p.Type()) || isContext(p.Type()) {
			continue
		}
		// The variable of the parameter itself does not live after the call.
		switch q := p.Type().Underlying().(type) {
		case *types.Pointer:
			if holds(q.Elem(), all) {
				return true
			}
		case *types.Slice:
			if holds(q.Elem(), all) {
				return true
			}
		case *types.Map:
			if holds(q.Key(), all) || holds(q.Elem(), all) {
				return true
			}
		default:
			if holds(p.Type(), all) {
				return true
			}
		}
	}
	for v := range u.globals {
		if holds(v.Type(), all) {
			return true
		}
	}
	if u.deps {
		for _, tn := range t.markedTypes() {
			srcs = append(srcs, t.memPlaces(types.NewPointer(tn.Type().Underlying())))
		}
		for _, p := range t.programImports() {
			for _, n := range p.Scope().Names() {
				v, ok := p.Scope().Lookup(n).(*types.Var)
				if !ok {
					continue
				}
				ty := v.Type()
				if sig, ok := ty.Underlying().(*types.Signature); ok {
					ty = sig.Results() // only a call gives the address to a program
				}
				if holds(ty, false) {
					return true
				}
			}
		}
	}
	return false
}
