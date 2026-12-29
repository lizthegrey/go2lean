package translate

import (
	"go/ast"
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
			if t.stateRoot(l) == nil || !sharesMemory(t.typeOf(l)) {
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
			return id != x && b.memory(id, flowState{})&^(usedWrite|usedAppend) != 0
		})
	}
	return false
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
