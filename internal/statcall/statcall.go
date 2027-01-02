// Package statcall checks the origin of a FileInfo observation in the
// translator and the standard library inventory.
package statcall

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Direct accepts only a fresh first result of fi, err := os.Stat(path).
// FileInfo is an open interface: an arbitrary ModTime method could mutate
// state, panic, or produce a different result on each call.
func Direct(root ast.Node, c *ast.CallExpr, info *types.Info) bool {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "ModTime" || len(c.Args) != 0 {
		return false
	}
	id, ok := ast.Unparen(sel.X).(*ast.Ident)
	if !ok {
		return false
	}
	v, ok := info.Uses[id].(*types.Var)
	if !ok {
		return false
	}
	var stack []ast.Node
	found, valid := false, true
	ast.Inspect(root, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if !valid {
			return false
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			if statBinding(x, v, info) {
				found = true
			}
		case *ast.Ident:
			if info.Uses[x] == v {
				valid = observation(stack, x)
			}
		}
		stack = append(stack, n)
		return true
	})
	return found && valid
}

func statBinding(s *ast.AssignStmt, v *types.Var, info *types.Info) bool {
	if s.Tok != token.DEFINE || len(s.Lhs) != 2 || len(s.Rhs) != 1 {
		return false
	}
	id, ok := s.Lhs[0].(*ast.Ident)
	if !ok || info.Defs[id] != v {
		return false
	}
	c, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
	if !ok {
		return false
	}
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || info.Selections[sel] != nil {
		return false
	}
	fn, ok := info.Uses[sel.Sel].(*types.Func)
	return ok && fn.Pkg() != nil && fn.Pkg().Path() == "os" && fn.Name() == "Stat"
}

// Forbid address taking, reassignment, capture, aliases and method values.
func observation(stack []ast.Node, id *ast.Ident) bool {
	for _, node := range stack {
		if _, ok := node.(*ast.FuncLit); ok {
			return false
		}
	}
	if len(stack) < 2 {
		return false
	}
	sel, ok := stack[len(stack)-1].(*ast.SelectorExpr)
	if !ok || sel.X != id {
		return false
	}
	call, ok := stack[len(stack)-2].(*ast.CallExpr)
	if !ok || call.Fun != sel || len(call.Args) != 0 {
		return false
	}
	// A deferred interface call can panic at registration (#1838).
	if len(stack) >= 3 {
		if d, ok := stack[len(stack)-3].(*ast.DeferStmt); ok && d.Call == call {
			return false
		}
	}
	switch sel.Sel.Name {
	case "Name", "Size", "IsDir", "ModTime":
		return true
	}
	return false
}
