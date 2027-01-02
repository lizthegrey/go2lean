package translate

import (
	"go/ast"
	"strconv"

	"github.com/kitproj/go2lean/internal/base64call"
)

// checkBase64 also sees method expressions and values, before any path
// through the standard-library registry can discard their receiver.
func (t *translator) checkBase64() {
	used := false
	for _, sel := range t.info.Selections {
		if sel.Obj().Pkg() != nil && sel.Obj().Pkg().Path() == "encoding/base64" {
			used = true
			break
		}
	}
	if !used {
		return
	}
	var checked, unsafe bool
	for _, file := range t.files {
		calls := map[*ast.SelectorExpr]*ast.CallExpr{}
		for n := range ast.Preorder(file) {
			switch x := n.(type) {
			case *ast.CallExpr:
				if sel, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok {
					calls[sel] = x
				}
			case *ast.SelectorExpr:
				sel := t.info.Selections[x]
				if sel == nil || sel.Obj().Pkg() == nil || sel.Obj().Pkg().Path() != "encoding/base64" {
					continue
				}
				if _, ok := stdModels["encoding/base64.Encoding."+x.Sel.Name]; !ok {
					continue
				}
				c := calls[x]
				if c == nil || !base64call.Direct(c, t.info) {
					t.unsupported(x, "encoding/base64 requires a direct StdEncoding call and Encode requires a fresh byte slice converted from a string")
					continue
				}
				if !checked {
					unsafe = t.programMayUse(base64Escapes)
					checked = true
				}
				if unsafe {
					t.unsupported(x, "encoding/base64.StdEncoding may be changed or escape in this program")
				}
			}
		}
	}
}

// StdEncoding is a replaceable pointer. Reject every use except a direct
// call of one of the read-only methods, including in init and dependencies.
// As in findStdSentinelWrite, scan untyped files by import name. Shadowing
// can cause a conservative refusal.
func base64Escapes(f *ast.File) bool {
	for _, imp := range f.Imports {
		path, _ := strconv.Unquote(imp.Path.Value)
		if path != "encoding/base64" {
			continue
		}
		name := "base64"
		if imp.Name != nil {
			name = imp.Name.Name
		}
		safe := map[ast.Expr]bool{}
		for n := range ast.Preorder(f) {
			switch x := n.(type) {
			case *ast.CallExpr:
				if s, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok {
					if _, ok := stdModels["encoding/base64.Encoding."+s.Sel.Name]; ok {
						safe[ast.Unparen(s.X)] = true
					}
				}
			case *ast.SelectorExpr:
				if id, ok := ast.Unparen(x.X).(*ast.Ident); ok && id.Name == name && x.Sel.Name == "StdEncoding" && !safe[x] {
					return true
				}
			case *ast.Ident:
				if name == "." && x.Name == "StdEncoding" && !safe[x] {
					return true
				}
			}
		}
	}
	return false
}
