// Package stringslicesort checks the local slice used by StringSlice.Sort
// for both the translator and the standard library inventory.
package stringslicesort

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Direct reports whether c sorts a fresh local in place.
func Direct(root ast.Node, c *ast.CallExpr, info *types.Info) bool {
	sel, ok := c.Fun.(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Sort" || len(c.Args) != 0 {
		return false
	}
	id, ok := sel.X.(*ast.Ident)
	return ok && Local(root, info.Uses[id], info)
}

// Local deliberately does not model sort.StringSlice as a general external
// type. The only backing store is the one allocated in this declaration.
func Local(root ast.Node, obj types.Object, info *types.Info) bool {
	v, ok := obj.(*types.Var)
	if !ok {
		return false
	}
	n, ok := types.Unalias(v.Type()).(*types.Named)
	if !ok || n.Obj().Name() != "StringSlice" || n.Obj().Pkg() == nil || n.Obj().Pkg() == v.Pkg() || n.Obj().Pkg().Path() != "sort" {
		return false
	}
	var stack []ast.Node
	fresh, valid := false, true
	ast.Inspect(root, func(node ast.Node) bool {
		if node == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if !valid {
			return false
		}
		switch x := node.(type) {
		case *ast.AssignStmt:
			if x.Tok == token.DEFINE && len(x.Lhs) == 1 && len(x.Rhs) == 1 {
				id, _ := x.Lhs[0].(*ast.Ident)
				c, _ := ast.Unparen(x.Rhs[0]).(*ast.CallExpr)
				if info.Defs[id] == v && c != nil && builtinCall(c, "make", info) {
					fresh = true
				}
			}
		case *ast.Ident:
			if info.Uses[x] == v {
				valid = allowed(stack, x, info)
			}
		}
		stack = append(stack, node)
		return true
	})
	return fresh && valid
}

func builtinCall(c *ast.CallExpr, name string, info *types.Info) bool {
	id, ok := c.Fun.(*ast.Ident)
	return ok && info.Uses[id] == types.Universe.Lookup(name)
}

// No slice aliases, element addresses, method values or captured variables.
// A range over the slice must not see it sorted during iteration.
func allowed(stack []ast.Node, id *ast.Ident, info *types.Info) bool {
	inRange := false
	for _, node := range stack {
		switch x := node.(type) {
		case *ast.FuncLit:
			return false
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				return false
			}
		case *ast.RangeStmt:
			inRange = true
		}
	}
	if len(stack) == 0 {
		return false
	}
	switch p := stack[len(stack)-1].(type) {
	case *ast.IndexExpr:
		return p.X == id
	case *ast.RangeStmt:
		return p.X == id
	case *ast.CallExpr:
		return builtinCall(p, "len", info)
	case *ast.SelectorExpr:
		if inRange || len(stack) < 3 || p.X != id || p.Sel.Name != "Sort" {
			return false
		}
		c, ok := stack[len(stack)-2].(*ast.CallExpr)
		stmt, _ := stack[len(stack)-3].(*ast.ExprStmt)
		return ok && c.Fun == p && stmt != nil && stmt.X == c
	}
	return false
}
