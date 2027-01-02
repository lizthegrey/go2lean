package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// sysClosures finds f := func() { ... } where every use of f is a
// synchronous call statement. No function value has to be stored. A copy,
// assignment, address, go or defer would need more than this static target.
func (t *translator) sysClosures(order []*ast.FuncDecl, add func(*ast.FuncDecl)) map[types.Object]*ast.FuncLit {
	var defs []types.Object
	named := map[types.Object]*ast.FuncLit{}
	direct := map[*ast.Ident]bool{}
	for _, fd := range order {
		if fd.Body == nil || t.sysLitOf[fd] != nil {
			continue // a literal is in the body of its enclosing function
		}
		for n := range ast.Preorder(fd.Body) {
			switch n := n.(type) {
			case *ast.AssignStmt:
				if n.Tok != token.DEFINE || len(n.Lhs) != 1 || len(n.Rhs) != 1 {
					continue
				}
				lit, ok := ast.Unparen(n.Rhs[0]).(*ast.FuncLit)
				if !ok || lit.Type.Params.NumFields() != 0 || lit.Type.Results.NumFields() != 0 {
					continue
				}
				if id, ok := n.Lhs[0].(*ast.Ident); ok && t.info.Defs[id] != nil {
					obj := t.info.Defs[id]
					defs = append(defs, obj)
					named[obj] = lit
				}
			case *ast.ExprStmt:
				if c, ok := ast.Unparen(n.X).(*ast.CallExpr); ok {
					if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
						direct[id] = true
					}
				}
			case *ast.Ident:
				if !direct[n] {
					delete(named, t.info.Uses[n])
				}
			}
		}
	}
	// sysCallees already saw the calls and go statements inside each
	// literal. Add its own body in declaration order for stable function IDs.
	for _, obj := range defs {
		if lit := named[obj]; lit != nil {
			add(t.sysLit(lit))
		}
	}
	return named
}
