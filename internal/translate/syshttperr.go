package translate

import (
	"go/ast"
	"go/types"
)

// A concurrent error has a numeric identity for each supported sentinel.
// Values of unknown errors use the separate text representation.
const sysHTTPClosed = 3

const httpClosedName = "ErrServerClosed"

func (t *translator) httpClosedErr(e ast.Expr) bool {
	var id *ast.Ident
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		id = x
	case *ast.SelectorExpr:
		id = x.Sel
	default:
		return false
	}
	v, ok := t.info.Uses[id].(*types.Var)
	return ok && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() &&
		v.Pkg().Path() == "net/http" && v.Name() == httpClosedName
}

func (t *translator) ownHTTPErrWrites() []contextErrWrite {
	var out []contextErrWrite
	for _, f := range t.files {
		out = append(out, contextErrWrites(f, func(e ast.Expr) string {
			if t.httpClosedErr(e) {
				return httpClosedName
			}
			return ""
		})...)
	}
	return out
}

// ListenAndServe can return the exported variable itself. Even code outside
// the system must not assign it or take its address, just as for context errors.
func (t *translator) httpErrChanges(at ast.Node) {
	if t.httpErrsChecked {
		return
	}
	t.httpErrsChecked = true
	own := t.ownHTTPErrWrites()
	for _, w := range own {
		t.unsupported(w.at, "a change of net/http.ErrServerClosed in a package with a concurrent HTTP model")
	}
	if len(own) != 0 {
		return
	}
	for _, p := range t.importsOf(t.pkg) {
		if why := t.depFactsOf(p).httpErrs; why != "" {
			t.unsupported(at, "a concurrent HTTP model and "+why)
			return
		}
	}
	if why := t.systemErrModuleWrite("net/http", map[string]int{httpClosedName: sysHTTPClosed}); why != "" {
		t.unsupported(at, "a concurrent HTTP model and "+why)
	}
}
