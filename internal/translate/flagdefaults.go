package translate

import (
	"go/ast"
	"strconv"
)

// CommandLine can be replaced or configured with SetOutput. Var and
// TextVar admit user String or marshaling methods. Lookup and both
// visitors expose a mutable *flag.Flag, even for a built-in registration.
// Check references, including function values and uses in trusted bodies.
var flagDefaultHooks = map[string]bool{
	"CommandLine": true, "Var": true, "TextVar": true, "Func": true, "BoolFunc": true,
	"Lookup": true, "Visit": true, "VisitAll": true,
}

// Files outside this package are untyped. A shadowed import can cause
// a conservative refusal. Assigning flag.Usage alone is harmless here:
// Parse can call Usage, but PrintDefaults does not.
func flagDefaultHook(f *ast.File) bool {
	for _, imp := range f.Imports {
		path, _ := strconv.Unquote(imp.Path.Value)
		if path != "flag" {
			continue
		}
		name := "flag"
		if imp.Name != nil {
			name = imp.Name.Name
		}
		for n := range ast.Preorder(f) {
			switch x := n.(type) {
			case *ast.SelectorExpr:
				if id, ok := ast.Unparen(x.X).(*ast.Ident); ok && id.Name == name && flagDefaultHooks[x.Sel.Name] {
					return true
				}
			case *ast.Ident:
				if name == "." && flagDefaultHooks[x.Name] {
					return true
				}
			}
		}
	}
	return false
}
