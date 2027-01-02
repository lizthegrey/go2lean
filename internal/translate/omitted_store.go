package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// storedStorage calls visit for each package-level variable that the function or the
// declaration n, which nothing verified uses, gives memory that other code can have too:
// cur = b, for a parameter b (issue #1431). The variable of the model would not change with
// that memory. checkStateUses has a stricter rule for the functions that are translated.
func (t *translator) storedStorage(n ast.Node, visit func(id *ast.Ident)) {
	var b *bodyFlow
	ast.Inspect(n, func(n ast.Node) bool {
		as, ok := n.(*ast.AssignStmt)
		if !ok {
			return true
		}
		for i, l := range as.Lhs {
			if t.stateRoot(l) == nil || !sharesMemory(t.typeOf(l)) && !errorIn(t.typeOf(l)) {
				continue
			}
			if b == nil {
				if t.paramUses == nil {
					t.findParamUses()
				}
				b = t.newBodyFlow(t.enclosing(as))
			}
			id, _ := t.placeRoot(l)
			switch {
			case errorIn(t.typeOf(l)) && b.errorShares(as.Rhs[min(i, len(as.Rhs)-1)]):
				visit(id)
			case !sharesMemory(t.typeOf(l)):
			case len(as.Lhs) != len(as.Rhs):
				if !b.fromLibrary(as.Rhs[0]) {
					visit(id)
				}
			case !t.freshDeep(as.Rhs[i], l) && !b.newCall(as.Rhs[i]) && (hasIndex(l) || !b.detached(as.Rhs[i])):
				visit(id) // a loop can give the same memory to two places with an index
			}
		}
		return true
	})
}

// sharedNode gives a place in the function fd, which nothing verified uses, or in initCode, that
// gives a slice, a map or the address of a place of a //lean:heap node a second name, or nil
// (issue #1434). It calls visit for each function of the package that the code can run, which
// needs its own check. home is nodeUses.home.
func (t *translator) sharedNode(fd *ast.FuncDecl, home string, visit func(*types.Func)) ast.Node {
	if fd == nil || fd.Body == nil {
		return nil
	}
	if t.paramUses == nil {
		t.findParamUses()
	}
	b := t.newBodyFlow(fd)
	if fd != t.initValues {
		return t.sharedNodeIn(b, fd, home, visit)
	}
	for _, s := range fd.Body.List {
		if at := t.sharedNodeIn(b, s, home, visit); at != nil {
			return at
		}
	}
	return nil
}

// sharedNodeIn is sharedNode for the part n of the body b.
func (t *translator) sharedNodeIn(b *bodyFlow, n ast.Node, home string, visit func(*types.Func)) ast.Node {
	var at ast.Node
	t.nodeContainerUses(n, false, func(e ast.Expr, _ string) {
		if at == nil && !b.onlyRead(e) && !b.newCall(e) && !b.newAppend(e) {
			at = e
		}
	})
	if at != nil {
		return at
	}
	u := &nodeUses{t: t, bodies: map[*types.Func]*bodyFlow{}, safe: map[*types.Var]bool{}, globals: map[*types.Var]bool{}, home: home}
	u.lookAt(b, n, visit)
	// (*node)(u) and reflect.ValueOf(p) give the node another name too.
	if u.shares || u.copied || u.converted || u.unseen != "" || len(u.exposed) > 0 {
		return n
	}
	return nil
}

// onlyRead tells if the code around e, a slice or a map, is a call that only reads or writes
// its elements, which hold no memory: string(e), bytes.Equal(e, x), copy(e, x), or
// append([]byte(nil), e...).
func (b *bodyFlow) onlyRead(e ast.Expr) bool {
	t := b.t
	c, ok := b.outer(e).(*ast.CallExpr)
	if !ok || mayShare(elemOf(t.typeOf(e))) {
		return false
	}
	if t.info.Types[c.Fun].IsType() {
		return isString(t.typeOf(c))
	}
	if isBuiltinCall(t.info, c, "copy") {
		return true
	}
	if isBuiltinCall(t.info, c, "append") {
		return c.Ellipsis.IsValid() && ast.Unparen(c.Args[0]) != ast.Unparen(e)
	}
	fn := t.callee(c)
	if fn == nil || !t.isStd(fn) {
		return false
	}
	for v := range fn.Type().(*types.Signature).Results().Variables() {
		if _, ok := v.Type().Underlying().(*types.Basic); !ok {
			return false
		}
	}
	r, known := stdReadsOf(fn)
	return known && r.calls == nil
}

// newAppend tells if e is an append to nil, to make(…) or to an empty literal, which gives new
// memory each time that it runs. A variable with such a value does not: a loop can put it in
// two nodes.
func (b *bodyFlow) newAppend(e ast.Expr) bool {
	i := b.t.info
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || !isBuiltinCall(i, c, "append") {
		return false
	}
	to := ast.Unparen(c.Args[0])
	for {
		c, ok := to.(*ast.CallExpr)
		if !ok || !i.Types[c.Fun].IsType() {
			break
		}
		to = ast.Unparen(c.Args[0]) // []byte(nil)
	}
	switch x := to.(type) {
	case *ast.CompositeLit:
		return len(x.Elts) == 0
	case *ast.CallExpr:
		return isBuiltinCall(i, x, "make")
	}
	return isNil(i, to)
}

// enclosing gives the function that has the node n, or varCode.
func (t *translator) enclosing(n ast.Node) *ast.FuncDecl {
	decl := t.varCode()
	t.eachFunc(func(fd *ast.FuncDecl, _ *types.Func) {
		if fd.Pos() <= n.Pos() && n.End() <= fd.End() {
			decl = fd
		}
	})
	return decl
}

// errorShares tells if an error in the value of e can hold memory that other code has: a
// slice in E{b}, or the pointer &E{n} of a variable (issue #1439).
func (b *bodyFlow) errorShares(e ast.Expr) bool {
	t := b.t
	e = ast.Unparen(e)
	ty := t.typeOf(e)
	if isNil(t.info, e) {
		return false
	}
	if isUnsafePointer(ty) {
		return true
	}
	switch x := e.(type) {
	case *ast.UnaryExpr:
		if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND {
			return b.errorShares(lit)
		}
	case *ast.CompositeLit:
		return slices.ContainsFunc(x.Elts, func(el ast.Expr) bool {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			return b.errorShares(el)
		})
	case *ast.CallExpr:
		if t.info.Types[x.Fun].IsType() {
			return (sharesMemory(ty) || errorIn(ty)) && b.errorShares(x.Args[0]) // string(b) is new
		}
		if isPkgFunc(t.info, x, "errors", "New") {
			return false
		}
		if isPkgFunc(t.info, x, "fmt", "Errorf") || isPkgFunc(t.info, x, "errors", "Join") {
			return x.Ellipsis.IsValid() && t.sharingErrors() || slices.ContainsFunc(x.Args, func(a ast.Expr) bool {
				return (types.IsInterface(t.typeOf(a)) || t.isErrorType(t.typeOf(a))) && b.errorShares(a)
			})
		}
	}
	if tup, ok := ty.(*types.Tuple); ok {
		return errorIn(tup) && t.sharingErrors()
	}
	if !types.IsInterface(ty) && !errorIn(ty) {
		return sharesMemory(ty) && !b.detached(e)
	}
	return t.sharingErrors() // an error that go2lean does not know
}

// errorIn tells if a value of type ty is or has an error.
func errorIn(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || isError(ty) })
	return found
}

// sharingErrors tells if the program can have an error that shares memory: with a slice or
// the like in it, or a pointer to a struct with a field.
func (t *translator) sharingErrors() bool {
	return t.errorsMade() || slices.ContainsFunc(t.methodTypes(), func(m methodType) bool {
		p, ok := m.ty.(*types.Pointer)
		if !ok || !m.implements(errorIface()) {
			return false
		}
		st, ok := p.Elem().Underlying().(*types.Struct)
		return ok && st.NumFields() > 0
	})
}

// detached tells if no other code has the memory of e after an assignment of e. The type of a
// variable that changes has no memory in memory (stateTypeWhy), so only the slices and maps
// of e itself count.
func (b *bodyFlow) detached(e ast.Expr) bool {
	t := b.t
	e = ast.Unparen(e)
	if isNil(t.info, e) || !sharesMemory(t.typeOf(e)) {
		return true
	}
	switch x := e.(type) {
	case *ast.SliceExpr:
		return !t.slicesArray(x) && b.detached(x.X)
	case *ast.CompositeLit:
		return !slices.ContainsFunc(x.Elts, func(el ast.Expr) bool {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			return !b.detached(el)
		})
	case *ast.CallExpr:
		switch {
		case t.info.Types[x.Fun].IsType(), isBuiltinCall(t.info, x, "append"):
			return b.detached(x.Args[0])
		case isBuiltinCall(t.info, x, "make"):
			return true
		}
		return b.newCall(x)
	case *ast.Ident:
		v, ok := t.info.Uses[x].(*types.Var)
		if !ok || isGlobalVar(v) || b.results[v] || b.litResults[v] || !b.isFresh(v) {
			return false
		}
		return !slices.ContainsFunc(b.uses[v], func(id *ast.Ident) bool {
			return id != x && (b.memory(id, flowState{})&^(usedWrite|usedAppend) != 0 || b.givenLater(id, x))
		})
	}
	return false
}

// givenLater tells if a function of the program can get the memory of the use id of a local
// variable while a package-level variable has it, since the use x of the same variable (issue
// #1702). A verified function would see one memory in two places. The code here can write it.
func (b *bodyFlow) givenLater(id, x *ast.Ident) (later bool) {
	v := b.t.info.Uses[id]
	b.onCall = func(c *ast.CallExpr, e ast.Expr) {
		later = later || b.t.runsProgram(c) && !(baseIdent(e) == id && b.overBefore(c, x, v))
	}
	b.memory(id, flowState{})
	b.onCall = nil
	return later
}

// overBefore tells if the call c is over each time that the code comes to x with the value
// that the variable v has in c.
func (b *bodyFlow) overBefore(c *ast.CallExpr, x *ast.Ident, v types.Object) bool {
	in := func(n ast.Node, pos token.Pos) bool { return n.Pos() <= pos && pos < n.End() }
	if c.End() > x.Pos() {
		return false
	}
	for n := b.parent[c]; n != nil; n = b.parent[n] {
		switch n := n.(type) {
		case *ast.FuncLit, *ast.DeferStmt, *ast.GoStmt:
			if !in(n, v.Pos()) {
				return false
			}
		case *ast.ForStmt:
			if in(n, x.Pos()) && !in(n.Body, v.Pos()) {
				return false
			}
		case *ast.RangeStmt:
			if in(n, x.Pos()) && !in(n.Body, v.Pos()) {
				return false
			}
		}
	}
	jumps := false
	ast.Inspect(b.fd, func(n ast.Node) bool {
		br, ok := n.(*ast.BranchStmt)
		jumps = jumps || ok && br.Tok == token.GOTO
		return !jumps
	})
	return !jumps
}

// runsProgram tells if the call can run code of the program: each one can but a call of a
// function of the standard library that gets no function, no interface and no method.
func (t *translator) runsProgram(c *ast.CallExpr) bool {
	fn := t.callee(c)
	if fn == nil || !t.isStd(fn) {
		return true
	}
	return slices.ContainsFunc(recvArgs(t, c), func(a ast.Expr) (runs bool) {
		typesIn(t.typeOf(a), func(ty types.Type) {
			_, isFunc := ty.Underlying().(*types.Signature)
			n, _ := ty.(*types.Named)
			runs = runs || isFunc || isTypeParam(ty) || types.IsInterface(ty) || n != nil && n.NumMethods() > 0 && n.Obj().Pkg() != nil && t.ofProgram(n.Obj().Pkg())
		})
		return runs
	})
}

// baseIdent gives the variable of the place or the part e, or nil: b for &b.f[1:].
func baseIdent(e ast.Expr) *ast.Ident {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			return x
		case *ast.SelectorExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		case *ast.UnaryExpr:
			e = x.X
		default:
			return nil
		}
	}
}

// newCall tells if e is a call that gives new memory each time.
func (b *bodyFlow) newCall(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	i := b.t.info
	return ok && (isPkgFunc(i, c, "slices", "Clone") || isPkgFunc(i, c, "bytes", "Clone") || isPkgFunc(i, c, "maps", "Clone") || b.fromLibrary(c))
}

// slicesArray tells if x is a slice of an array, which is the memory of the array itself.
func (t *translator) slicesArray(x *ast.SliceExpr) bool {
	return slices.ContainsFunc(termsOf(t.typeOf(x.X)), func(ty types.Type) bool {
		switch ty.Underlying().(type) {
		case *types.Array, *types.Pointer:
			return true
		}
		return false
	})
}

// fromLibrary tells if e is a call of the standard library that gives only new memory.
// flag.Args gives each caller the same slice.
func (b *bodyFlow) fromLibrary(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return false
	}
	fn := b.t.callee(c)
	return fn != nil && b.t.isStd(fn) && fn.Pkg().Path() != "flag" && b.newValue(c, nil)
}
