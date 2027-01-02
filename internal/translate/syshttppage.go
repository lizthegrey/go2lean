package translate

import (
	"go/ast"
	"go/types"
)

// w.Write([]byte(page)) in a handler (#928), for a package-level variable page
// with a //go:embed line. The model has no value for it, as for all that a handler
// writes. The linker gives the variable its value, and no code can change it: only
// this package has its name, and each use of it is this conversion, a copy.

// httpPages gives these variables.
func (t *translator) httpPages() map[types.Object]bool {
	if t.pages != nil {
		return t.pages
	}
	t.pages = map[types.Object]bool{}
	for vs := range t.embedded() {
		if len(vs.Names) != 1 || len(vs.Values) != 0 {
			continue
		}
		v := t.info.Defs[vs.Names[0]]
		if v != nil && !v.Exported() && types.Identical(v.Type(), types.Typ[types.String]) {
			t.pages[v] = true
		}
	}
	if len(t.pages) == 0 {
		return t.pages
	}
	allowed := map[*ast.Ident]bool{}
	for _, lit := range t.httpHandlerLits() {
		ast.Inspect(lit.Body, func(n ast.Node) bool {
			if c, ok := n.(*ast.CallExpr); ok && len(c.Args) == 1 && t.info.Types[c.Fun].IsType() && byteSlice(t.info.TypeOf(c)) {
				if id, ok := ast.Unparen(c.Args[0]).(*ast.Ident); ok {
					allowed[id] = true
				}
			}
			return true
		})
	}
	for id, obj := range t.usesInCode() {
		if t.pages[obj] && !allowed[id] {
			delete(t.pages, obj)
		}
	}
	return t.pages
}

// httpHandlerLits gives the function literals of the package that are handlers of
// a ServeMux.
func (t *translator) httpHandlerLits() []*ast.FuncLit {
	var out []*ast.FuncLit
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			c, ok := n.(*ast.CallExpr)
			if !ok || len(c.Args) != 2 {
				return true
			}
			lit, ok := ast.Unparen(c.Args[1]).(*ast.FuncLit)
			if fn := t.callee(c); ok && fn != nil && fn.FullName() == "(*net/http.ServeMux).HandleFunc" {
				out = append(out, lit)
			}
			return true
		})
	}
	return out
}
