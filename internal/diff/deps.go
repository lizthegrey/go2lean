package diff

import (
	"fmt"
	"go/types"
	"regexp"
	"slices"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// The types of other packages of the program (issue #146). A struct of the
// package under test can have a field whose type is a struct of another
// package, and a function a parameter or a result of a named type of one.
// The Lean side prints a value with GoShow, so each struct of another
// package that the values reach needs an instance too, under its Lean name
// (the namespace of its package, from the root). The Go side imports the
// package by a name of its own (goDepAlias), and names the type with it.

// testDeps gives the Lean namespace of each other package of the program
// that the package under test uses, by import path. Set it with testPkg
// (setTestPkg), under testPkgMu.
var testDeps map[string]string

// testImports gives the import paths of the packages that the Go test has
// named since setTestPkg, in the order of their numbers (goDepAlias).
var testImports []string

// testErrTypes are the Lean names of the structs of the package that have an
// instance of ErrType in its model. An error type that the translator refuses,
// such as one whose Error method has a //lean:requires line, has none (issue
// #719).
var testErrTypes map[string]bool

var errTypeRE = regexp.MustCompile(`(?m)^instance : ErrType (\S+) where`)

// noErrorText tells if the Lean side cannot print a value of type t, because it
// has a value of an error type of the package with no ErrType instance.
func noErrorText(t types.Type) bool { return noErrorTextIn(t, &typeSet{}) }

func noErrorTextIn(t types.Type, seen *typeSet) bool {
	t = types.Unalias(t)
	if seen.has(t) {
		return false
	}
	if n, ok := t.(*types.Named); ok && printsError(n) {
		_, isStruct := n.Underlying().(*types.Struct)
		return isStruct && n.Obj().Pkg() == testPkg && n.TypeArgs().Len() == 0 && !testErrTypes[translate.LeanName(n.Obj().Name())]
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if noErrorTextIn(u.Field(i).Type(), seen) {
				return true
			}
		}
	case *types.Slice:
		return noErrorTextIn(u.Elem(), seen)
	case *types.Array:
		return noErrorTextIn(u.Elem(), seen)
	case *types.Pointer:
		return noErrorTextIn(u.Elem(), seen)
	case *types.Map:
		return noErrorTextIn(u.Key(), seen) || noErrorTextIn(u.Elem(), seen)
	}
	return false
}

// printsNoErrorText tells if the test of fn prints a value that noErrorText
// finds: a result, or a parameter that fn writes.
func printsNoErrorText(fn translate.Func) bool {
	sig := fn.Obj.Type().(*types.Signature)
	for i := 0; i < sig.Results().Len(); i++ {
		if noErrorText(sig.Results().At(i).Type()) {
			return true
		}
	}
	params := allParams(sig)
	for _, i := range fn.InOut {
		if i < len(params) && noErrorText(params[i].Type()) {
			return true
		}
	}
	return false
}

// testOmitted tells if the model leaves out a field of a struct in a type
// (translate.Result.HasOmitted). Set it with testPkg.
var testOmitted func(types.Type) bool

// setTestPkg sets testPkg, testDeps and testImports for the translation res.
func setTestPkg(res *translate.Result) {
	testPkg = res.Package
	testOmitted = res.HasOmitted
	testDeps = map[string]string{}
	testImports = nil
	testErrTypes = map[string]bool{}
	for _, m := range errTypeRE.FindAllStringSubmatch(res.Gen, -1) {
		testErrTypes[m[1]] = true
	}
	for _, d := range res.Program {
		testDeps[d.Path] = d.Namespace
	}
}

// depNamed gives the Lean name of n, a named type of another package of the
// program, or "" if it is not one. For an instance of a generic type it is the name
// of the generic type (see instanceOf).
func depNamed(n *types.Named) string {
	p := n.Obj().Pkg()
	if p == nil || p == testPkg {
		return ""
	}
	ns, ok := testDeps[p.Path()]
	if !ok {
		return ""
	}
	return "_root_." + ns + "." + translate.LeanName(n.Obj().Name())
}

// instanceOf gives the Lean type of n, whose Lean name is name: with its type arguments, if
// it has some.
func instanceOf(n *types.Named, name string) string {
	if n.TypeArgs().Len() == 0 {
		return name
	}
	for a := range n.TypeArgs().Types() {
		name += " " + leanType(a)
	}
	return "(" + name + ")"
}

// goMakes tells if the Go test can write a value of the type t, or a conversion to it: it
// cannot name an unexported type or field of another package, nor import an internal
// package of another tree.
func goMakes(t types.Type) bool { return goMakesIn(t, &typeSet{}) }

// goMakesIn is goMakes, where seen has the types that the walk has met: a struct can hold
// itself, as in type node struct{ next *node }.
func goMakesIn(t types.Type, seen *typeSet) bool {
	t = types.Unalias(t)
	if stateKind(t) != "" || seen.has(t) {
		return true
	}
	if _, ok := t.(*types.Named); ok && !goNames(t) {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if !goNamesField(f) || !goMakesIn(f.Type(), seen) {
				return false
			}
		}
	case *types.Slice:
		return goMakesIn(u.Elem(), seen)
	case *types.Array:
		return goMakesIn(u.Elem(), seen)
	case *types.Pointer:
		// nil needs only the name of the type.
		if elem := types.Unalias(u.Elem()); otherPkg(elem) {
			return goNames(elem)
		}
		return goMakesIn(u.Elem(), seen)
	case *types.Map:
		return goMakesIn(u.Key(), seen) && goMakesIn(u.Elem(), seen)
	}
	return true
}

// otherPkg tells if t is a named type of another package than the one under test.
func otherPkg(t types.Type) bool {
	n, ok := t.(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg() != testPkg
}

// goNames tells if the Go test can write the type t: the names in it, and not the fields of
// the named structs.
func goNames(t types.Type) bool {
	all := func(ts *types.Tuple) bool {
		for v := range ts.Variables() {
			if !goNames(v.Type()) {
				return false
			}
		}
		return true
	}
	switch t := types.Unalias(t).(type) {
	case *types.Named:
		if otherPkg(t) && (!t.Obj().Exported() || !canImport(testPkg.Path(), t.Obj().Pkg().Path())) {
			return false
		}
		for a := range t.TypeArgs().Types() {
			if !goNames(a) {
				return false
			}
		}
	case *types.Struct:
		for f := range t.Fields() {
			if !goNamesField(f) || !goNames(f.Type()) {
				return false
			}
		}
	case *types.Slice:
		return goNames(t.Elem())
	case *types.Array:
		return goNames(t.Elem())
	case *types.Pointer:
		return goNames(t.Elem())
	case *types.Chan:
		return goNames(t.Elem())
	case *types.Map:
		return goNames(t.Key()) && goNames(t.Elem())
	case *types.Signature:
		return all(t.Params()) && all(t.Results())
	}
	return true
}

// goNamesField tells if the Go test can write the name of the field f. An unexported one
// belongs to the package that declares it, also in a type of another package.
func goNamesField(f *types.Var) bool { return f.Exported() || f.Pkg() == testPkg }

// canImport tells if the package from can import the package path: one with an element
// internal is only for the tree of the parent of the last such element.
func canImport(from, path string) bool {
	elems := strings.Split(path, "/")
	for i := len(elems) - 1; i >= 0; i-- {
		if elems[i] == "internal" {
			parent := strings.Join(elems[:i], "/")
			return from == parent || strings.HasPrefix(from, parent+"/")
		}
	}
	return true
}

// omittedWhy gives the reason why the test cannot call fn if the model leaves out a field of a
// struct in its parameters or results (issue #1789), or "".
func omittedWhy(fn translate.Func) string {
	sig := fn.Obj.Type().(*types.Signature)
	for _, v := range append(allParams(sig), slices.Collect(sig.Results().Variables())...) {
		if testOmitted != nil && testOmitted(v.Type()) {
			return "the model leaves out a field of a struct in " + types.TypeString(v.Type(), messageQualifier) + ", so it does not have the whole value"
		}
	}
	return ""
}

// depTypeWhy gives the reason why the test cannot call fn: a type of another package that
// the Lean side cannot print, or that the Go side cannot write, or "".
func depTypeWhy(fn translate.Func) string {
	sig := fn.Obj.Type().(*types.Signature)
	if why := omittedWhy(fn); why != "" {
		return why
	}
	if fn.Tree {
		return "the test cannot make the value of a caller that the function writes through reflect"
	}
	name := func(t types.Type) string { return types.TypeString(t, messageQualifier) }
	for _, p := range allParams(sig) {
		if translate.HeapPtrElem(p.Type()) != nil {
			continue
		}
		if !leanNames(p.Type()) {
			return "the Lean side has no name for a type in " + name(p.Type())
		}
		if !goMakes(p.Type()) {
			return "the Go test cannot write a value of the type " + name(p.Type()) + ": it has an unexported name of another package, or a type of an internal package"
		}
	}
	for r := range sig.Results().Variables() {
		if translate.HeapPtrElem(r.Type()) != nil {
			continue
		}
		if !leanNames(r.Type()) {
			return "the Lean side has no name for a type in " + name(r.Type())
		}
		if convertsStruct(r.Type(), fn.Obj.Pkg()) && !goNames(r.Type().Underlying()) {
			return "the Go test cannot write the type " + name(r.Type()) + ": it has an unexported name of another package, or a type of an internal package"
		}
	}
	return ""
}

// leanWrites tells if leanType has the Lean type of t, a type argument: a struct need not use
// it, so it can be a type that no input or result has. path has the named types on the way
// to t.
func leanWrites(t types.Type, path []types.Type) bool {
	t = types.Unalias(t)
	if stateKind(t) != "" || translate.HeapPtrElem(t) != nil || isError(t) || isAny(t) {
		return true
	}
	if n, ok := t.(*types.Named); ok {
		for _, p := range path {
			if types.Identical(p, n) {
				return false
			}
		}
		path = append(path[:len(path):len(path)], n)
		if _, isStruct := n.Underlying().(*types.Struct); isStruct {
			for a := range n.TypeArgs().Types() {
				if !leanWrites(a, path) {
					return false
				}
			}
			return n.Obj().Pkg() == testPkg || depNamed(n) != ""
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsInteger|types.IsBoolean|types.IsString|types.IsFloat) != 0
	case *types.Struct:
		return u.NumFields() == 0
	case *types.Slice:
		return leanWrites(u.Elem(), path)
	case *types.Array:
		return leanWrites(u.Elem(), path)
	case *types.Map:
		return leanWrites(u.Key(), path) && leanWrites(u.Elem(), path)
	}
	return false
}

// leanNames tells if the Lean side can print a struct in t: each struct of
// another package in it has a Lean name here (depNamed). It has none if its
// package is not one of the program. The Lean library prints the structs of the
// standard library. A type with an Error method is printed with it, whatever
// its fields are.
func leanNames(t types.Type) bool { return leanNamesIn(t, &typeSet{}) }

// leanNamesIn is leanNames, where seen has the types that the walk has met.
func leanNamesIn(t types.Type, seen *typeSet) bool {
	t = types.Unalias(t)
	if stateKind(t) != "" || seen.has(t) {
		return true
	}
	if n, ok := t.(*types.Named); ok {
		for a := range n.TypeArgs().Types() {
			if !leanWrites(a, nil) || !leanNamesIn(a, seen) {
				return false
			}
		}
		if _, isStruct := n.Underlying().(*types.Struct); isStruct {
			if p := n.Obj().Pkg(); p != testPkg && depNamed(n) == "" {
				return p != nil && translate.IsStdPath(p.Path())
			}
			if printsError(n) {
				return true
			}
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !leanNamesIn(u.Field(i).Type(), seen) {
				return false
			}
		}
	case *types.Slice:
		return leanNamesIn(u.Elem(), seen)
	case *types.Array:
		return leanNamesIn(u.Elem(), seen)
	case *types.Map:
		return leanNamesIn(u.Key(), seen) && leanNamesIn(u.Elem(), seen)
	}
	return true
}

// leanPrints tells if the Lean side can print a value of type t.
func leanPrints(t types.Type) bool { return supported(t) && leanNames(t) && !noErrorText(t) }

// leanShowInstances gives the GoShow instances of the structs that the structs of res and
// the functions fns (the ones that the test calls) reach, each after the ones of its
// fields: a struct of another package can hold one of this package, as gen.Box[Q] does. A
// struct that has no Lean name here, or that holds one, gets none, and so does one with a
// pointer or a function field, which has no inputs: a function that prints it cannot be
// tested, but the others can.
func leanShowInstances(res *translate.Result, fns []translate.Func) string {
	var b strings.Builder
	own := map[types.Object]bool{}
	for _, s := range res.Structs {
		own[s] = true
	}
	var seen typeSet
	var visit func(t types.Type)
	visit = func(t types.Type) {
		t = types.Unalias(t)
		if seen.has(t) {
			return
		}
		switch u := t.Underlying().(type) {
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				visit(u.Field(i).Type())
			}
			if n, ok := t.(*types.Named); ok && leanPrints(n) && (res.HasOmitted == nil || !res.HasOmitted(n)) {
				if own[n.Obj()] || depNamed(n) != "" || n.TypeArgs().Len() > 0 {
					b.WriteString(leanShowInstanceAs(n, leanTypeName(n)))
				}
			}
		case *types.Slice:
			visit(u.Elem())
		case *types.Array:
			visit(u.Elem())
		case *types.Map:
			visit(u.Key())
			visit(u.Elem())
		case *types.Pointer:
			visit(u.Elem())
		}
	}
	for _, s := range res.Structs {
		visit(s.Type())
	}
	for _, fn := range fns {
		sig := fn.Obj.Type().(*types.Signature)
		for _, p := range allParams(sig) {
			visit(p.Type())
		}
		for i := 0; i < sig.Results().Len(); i++ {
			visit(sig.Results().At(i).Type())
		}
	}
	return b.String()
}

// calledFuncs gives the functions of calls, each once.
func calledFuncs(calls []call) []translate.Func {
	var fns []translate.Func
	seen := map[string]bool{}
	for _, c := range calls {
		if !seen[c.fn.Name] {
			seen[c.fn.Name] = true
			fns = append(fns, c.fn)
		}
	}
	return fns
}

// goTestImports are the packages that every Go test file imports, by their
// own names. The test names another package by goDepAlias.
var goTestImports = map[string]bool{"bytes": true, "fmt": true, "math": true, "reflect": true, "strings": true, "testing": true, "time": true}

// goDepAlias gives the name by which the Go test imports the package path: a
// name of its own, because the name of the package can be taken in the test
// (a predeclared name such as len, a declaration of the package under test or
// of its _test.go files, a helper, a variable, or another package of the same
// name).
func goDepAlias(path string) string {
	for i, p := range testImports {
		if p == path {
			return fmt.Sprintf("go2leanDep%d", i)
		}
	}
	testImports = append(testImports, path)
	return fmt.Sprintf("go2leanDep%d", len(testImports)-1)
}

// goDepImports gives the imports of the packages that body, the text of the
// Go test, names by goDepAlias.
func goDepImports(body string) string {
	var b strings.Builder
	for i, p := range testImports {
		// Not one that only a text that is not in the test names: Go rejects
		// an import that is not used.
		if name := fmt.Sprintf("go2leanDep%d", i); strings.Contains(body, name+".") {
			fmt.Fprintf(&b, "import %s %q\n", name, p)
		}
	}
	if b.Len() > 0 {
		b.WriteString("\n")
	}
	return b.String()
}

// typeSet is a set of types: two instances of a generic type with the same type arguments
// are one type, and can be two values of types.Type.
type typeSet []types.Type

// has tells if t is in the set, and adds it.
func (s *typeSet) has(t types.Type) bool {
	for _, u := range *s {
		if types.Identical(t, u) {
			return true
		}
	}
	*s = append(*s, t)
	return false
}
