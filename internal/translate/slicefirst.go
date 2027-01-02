package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

// Comparisons of the addresses of the first elements of two slices (issue #1380).
//
// &a[0] == &b[0] tells if a and b start at the same memory. The model has no
// addresses, so the result is an input (inputs.go): a value that a proof does
// not know, new at each comparison (Std.sameFirst). One fact is known. If the
// addresses are the same, so are the elements, up to the smaller length: the
// result is false if they differ there. An empty slice panics.
//
// The elements are integers, booleans or strings, which have an equality in
// Lean that is the one of Go. The operands have no call, so that their order
// does not matter. A contract, and a place that cannot read an input, have an
// error, as for the comparison of a slice with nil (slicenil.go).

// firstElems gives the slices a and b if e is &a[0] == &b[0] or &a[0] != &b[0],
// and else nil.
func (t *translator) firstElems(e *ast.BinaryExpr) (a, b ast.Expr) {
	if e.Op != token.EQL && e.Op != token.NEQ || hasCall(t.info, e) {
		return nil, nil
	}
	a, b = t.firstElemOf(e.X), t.firstElemOf(e.Y)
	if a == nil || b == nil {
		return nil, nil
	}
	return a, b
}

// firstElemOf gives the slice s if e is &s[0], and else nil.
func (t *translator) firstElemOf(e ast.Expr) ast.Expr {
	u, ok := ast.Unparen(e).(*ast.UnaryExpr)
	if !ok || u.Op != token.AND {
		return nil
	}
	ix, ok := ast.Unparen(u.X).(*ast.IndexExpr)
	if !ok {
		return nil
	}
	i := t.info.Types[ix.Index].Value
	if i == nil || constant.Sign(i) != 0 {
		return nil
	}
	ty := t.info.TypeOf(ix.X)
	if !isSliceType(ty) || isNetBytes(ty) {
		return nil
	}
	el := ty.Underlying().(*types.Slice).Elem()
	if !isInteger(el) && !isBool(el) && !isString(el) {
		return nil
	}
	return ix.X
}

// sameFirst translates e, the comparison &a[0] == &b[0] or &a[0] != &b[0].
func (f *funcCtx) sameFirst(e *ast.BinaryExpr, a, b ast.Expr) string {
	if where := f.noIO(); where != "" {
		return f.t.unsupported(e, "comparison of the addresses of two elements "+where+": the model has no addresses, and reads the result as an input, only in a function or a method that is called directly")
	}
	c := "(← Std.sameFirst (← Slice.withFirst " + atom(f.value(a)) + ") (← Slice.withFirst " + atom(f.value(b)) + "))"
	if e.Op == token.NEQ {
		c = "(!" + c + ")"
	}
	return c
}
