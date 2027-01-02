package translate

import (
	"fmt"
	"go/ast"
	"go/types"
)

// An append to a new slice (#1566): append([]T{…}, s...), append([]T(nil), s...),
// append(make([]T, n), x) and append([]byte("x"), b...) are expressions like any other. Nothing else has the memory
// of the first argument (newSlice), so nothing shares memory with the result, if the
// elements hold none: Go copies the elements, and an element that is a slice, a map or
// a pointer would share its memory with the element of s.

// appendsToNew tells if the call is such an append.
func (f *funcCtx) appendsToNew(c *ast.CallExpr) bool {
	t := f.t
	if !t.isBuiltinAppend(c) || len(c.Args) < 2 || f.pure || !newSlice(t, c.Args[0]) && !t.fromString(c.Args[0]) {
		return false
	}
	s, ok := t.typeOf(c).Underlying().(*types.Slice)
	return ok && !mayShare(s.Elem())
}

// fromString tells if e is a conversion of a string to a slice, which is new memory.
func (t *translator) fromString(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	return ok && len(c.Args) == 1 && t.info.Types[c.Fun].IsType() && isString(t.typeOf(c.Args[0]))
}

// appendNew translates an append that appendsToNew accepts. Go evaluates the arguments
// from the left, and so do the pushes, since nothing of the first argument can change.
func (f *funcCtx) appendNew(c *ast.CallExpr) string {
	cur := atom(f.valueAs(c.Args[0], f.t.typeOf(c)))
	if c.Ellipsis.IsValid() {
		return fmt.Sprintf("(← %s.pushAll %s)", cur, atom(f.spreadValue(c.Args[1])))
	}
	elem := f.t.typeOf(c).Underlying().(*types.Slice).Elem()
	for _, x := range c.Args[1:] {
		cur = fmt.Sprintf("(← %s.push %s)", cur, atom(f.valueAs(x, elem)))
	}
	return cur
}
