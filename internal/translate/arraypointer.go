package translate

import (
	"go/ast"
	"go/types"
)

// derefArrayIndexes writes each index of a pointer to an array as Go defines
// it: p[i] is (*p)[i] (issue #959). It changes the syntax tree before any
// analysis reads it, so each check of the memory that p points to sees the
// pointer, as it does for a (*p)[i] in the code. info gets the types of the new
// nodes.
func derefArrayIndexes(n ast.Node, info *types.Info) {
	ast.Inspect(n, func(n ast.Node) bool {
		ix, ok := n.(*ast.IndexExpr)
		if !ok {
			return true
		}
		tv, ok := info.Types[ix.X]
		if !ok || !tv.IsValue() {
			return true
		}
		if !isArrayPointer(tv.Type) {
			return true
		}
		star := &ast.StarExpr{Star: ix.X.Pos(), X: ix.X}
		paren := &ast.ParenExpr{Lparen: ix.X.Pos(), X: star, Rparen: ix.X.End() - 1}
		// *p is a variable, as p[i] is.
		at := info.Types[ix]
		at.Type = tv.Type.Underlying().(*types.Pointer).Elem()
		info.Types[star], info.Types[paren] = at, at
		ix.X = paren
		return true
	})
}

// isArrayPointer tells if ty is a pointer to an array.
func isArrayPointer(ty types.Type) bool {
	ptr, ok := ty.Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	_, ok = ptr.Elem().Underlying().(*types.Array)
	return ok
}
