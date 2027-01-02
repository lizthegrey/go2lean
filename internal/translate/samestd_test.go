package translate

import (
	"go/importer"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
	"testing"
)

// samestd.txt must have each exported function of its packages, so that somebody looks at one that
// a new version of Go adds. Until then it is an input (isSameStd), which is the safe side.
func TestSameStd(t *testing.T) {
	imp := importer.ForCompiler(token.NewFileSet(), "source", nil)
	for _, path := range slices.Sorted(maps.Keys(sameStd)) {
		pkg, err := imp.Import(path)
		if err != nil {
			t.Fatal(err)
		}
		var missing []string
		look := func(fn *types.Func) {
			if _, ok := sameStd[path][funcKey(fn)]; !ok && fn.Exported() {
				missing = append(missing, funcKey(fn))
			}
		}
		for _, name := range pkg.Scope().Names() {
			switch o := pkg.Scope().Lookup(name).(type) {
			case *types.Func:
				look(o)
			case *types.TypeName:
				n, ok := o.Type().(*types.Named)
				if !ok || !o.Exported() {
					continue
				}
				for m := range n.Methods() {
					look(m)
				}
				if i, ok := n.Underlying().(*types.Interface); ok {
					for m := range i.ExplicitMethods() {
						look(m)
					}
				}
			}
		}
		if len(missing) > 0 {
			t.Errorf("samestd.txt has no line for these functions of %s: read each one, and the code that it calls, and add it, with a minus if it can give another result for the same arguments: %s", path, strings.Join(missing, " "))
		}
	}
}

// A function that is not in samestd.txt is an input.
func TestSameStdUnknown(t *testing.T) {
	tr := &translator{pkg: types.NewPackage("p", "p")}
	for name, want := range map[string]bool{"ToUpper": true, "NewInTheNextGo": false} {
		fn := types.NewFunc(token.NoPos, types.NewPackage("strings", "strings"), name, types.NewSignatureType(nil, nil, nil, nil, nil, false))
		if got := tr.isSameStd(fn); got != want {
			t.Errorf("isSameStd(strings.%s) = %v, want %v", name, got, want)
		}
	}
}
