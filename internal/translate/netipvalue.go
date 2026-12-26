package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

func isNetipValue(ty types.Type) bool {
	path, name, ptr := sysNamed(ty)
	return path == "net/netip" && !ptr && (name == "Addr" || name == "Prefix")
}

// checkNetip tracks only the ParseAddr calls whose parse error cannot escape
// or be inspected. A useful address result may still be returned or copied.
func (t *translator) checkNetip() {
	if !slices.ContainsFunc(t.pkg.Imports(), func(p *types.Package) bool { return p.Path() == "net/netip" }) {
		return
	}
	t.netipParse = map[*ast.CallExpr]bool{}
	for _, file := range t.files {
		var stack []ast.Node
		parent := map[ast.Node]ast.Node{}
		uses := map[types.Object][]*ast.Ident{}
		var parses []*ast.CallExpr
		ast.Inspect(file, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if len(stack) > 0 {
				parent[n] = stack[len(stack)-1]
			}
			stack = append(stack, n)
			switch n := n.(type) {
			case *ast.Ident:
				if obj := t.info.Uses[n]; obj != nil {
					uses[obj] = append(uses[obj], n)
				}
			case *ast.CallExpr:
				if fn := t.callee(n); fn != nil && fn.Pkg() != nil && fn.Pkg() != t.pkg && fn.Pkg().Path() == "net/netip" && fn.Name() == "ParseAddr" {
					parses = append(parses, n)
				}
			}
			return true
		})
		for _, c := range parses {
			body := netipCallBody(c, parent)
			if body != nil && t.nilOnlySecondResult(c, file.Comments, parent, func(v types.Object) []*ast.Ident { return uses[v] }, body) {
				t.netipParse[c] = true
			}
		}
	}
}

func netipCallBody(c *ast.CallExpr, parent map[ast.Node]ast.Node) *ast.BlockStmt {
	for node := parent[c]; node != nil; node = parent[node] {
		switch node := node.(type) {
		case *ast.FuncDecl:
			return node.Body
		case *ast.FuncLit:
			return node.Body
		}
	}
	return nil
}
