// Package base64call shares the call-site restrictions between the translator
// and the inventory. Only the translator also checks for writes in other files.
package base64call

import (
	"go/ast"
	"go/types"
)

// Direct recognizes a method call on the package variable itself. The model
// drops the receiver, so even a value of the right type is insufficient.
func Direct(c *ast.CallExpr, info *types.Info) bool {
	sel, _ := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	s := info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal || len(s.Index()) != 1 {
		return false
	}
	var id *ast.Ident
	switch x := ast.Unparen(sel.X).(type) {
	case *ast.Ident:
		id = x
	case *ast.SelectorExpr:
		id = x.Sel
	}
	v, _ := info.Uses[id].(*types.Var)
	if v == nil || v.Pkg() == nil || v.Pkg().Path() != "encoding/base64" || v.Parent() != v.Pkg().Scope() || v.Name() != "StdEncoding" {
		return false
	}
	if sel.Sel.Name != "Encode" {
		return true
	}
	// The model reads the source as a snapshot. Require fresh storage
	// from a string conversion to rule out overlap with the destination.
	if len(c.Args) != 2 {
		return false
	}
	conv, ok := ast.Unparen(c.Args[1]).(*ast.CallExpr)
	if !ok || !info.Types[conv.Fun].IsType() || len(conv.Args) != 1 {
		return false
	}
	b, ok := info.TypeOf(conv.Args[0]).Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}
