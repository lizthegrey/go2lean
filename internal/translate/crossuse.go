package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"sort"
	"strings"
)

// CrossUse is a use of a declaration of another package of the module: a type, a
// function, a method or a package-level variable. A constant is not one, as the
// model folds it, and neither is a field, as it is a part of its type, or a name in a
// declaration such as var _ I = (*T)(nil), as it is only for the compiler.
type CrossUse struct {
	Pos  token.Position
	Name string // pkg.Name or pkg.T.Method
	Kind string // "type", "function", "method" or "variable"
	// Why says why the model of the other package does not have the declaration,
	// or is "".
	Why string
	// In is the function or the method (T.M) with the use in its receiver, parameters,
	// results or body, or "" for a use in another declaration.
	In string
}

// CrossUses gives each use, in the package in dir, of a declaration of another
// package of its module, and if the model of that package has it. It looks at the
// source and not at the errors of the package in dir, so an error there does not
// hide a use. It is for cmd/multipkg, and the translation does not use it.
func CrossUses(dir string, opts Options) (uses []CrossUse, err error) {
	srcs, err := readDir(dir)
	if err != nil {
		return nil, err
	}
	opts.Dir = dir
	opts.noCopies = true
	t, err := check(srcs, opts)
	if err != nil {
		return nil, err
	}
	defer func() {
		if r := recover(); r != nil {
			uses, err = nil, t.internalError(r)
		}
	}()
	checks := t.compileChecks()
	in := func(at token.Pos) string {
		for _, f := range t.files {
			for _, d := range f.Decls {
				if fd, ok := d.(*ast.FuncDecl); ok && fd.Pos() <= at && at < fd.End() {
					if fn, ok := t.info.Defs[fd.Name].(*types.Func); ok {
						return funcKey(fn)
					}
				}
			}
		}
		return ""
	}
	for id, obj := range t.usesInCode() {
		if !t.isDep(obj.Pkg()) || slices.ContainsFunc(checks, func(s *ast.ValueSpec) bool { return s.Pos() <= id.Pos() && id.Pos() < s.End() }) {
			continue
		}
		u := CrossUse{Pos: t.fset.Position(id.Pos()), Name: obj.Pkg().Name() + "." + obj.Name(), In: in(id.Pos())}
		switch obj := obj.(type) {
		case *types.TypeName:
			u.Kind, u.Why = "type", t.notInModel(obj, obj.Name())
		case *types.Func:
			obj, u.Kind = obj.Origin(), "function"
			u.Name = obj.Pkg().Name() + "." + funcKey(obj)
			if recv := obj.Type().(*types.Signature).Recv(); recv != nil {
				if u.Kind = "method"; types.IsInterface(recv.Type()) {
					u.Why = "a method of an interface of another package"
					break
				}
			}
			u.Why = t.notInModel(obj, funcKey(obj))
		case *types.Var:
			if obj.IsField() || obj.Parent() != obj.Pkg().Scope() {
				continue
			}
			u.Kind = "variable"
			_, _, u.Why = t.depVarOf(obj)
		default:
			continue
		}
		uses = append(uses, u)
	}
	sort.Slice(uses, func(i, j int) bool {
		a, b := uses[i].Pos, uses[j].Pos
		return a.Filename < b.Filename || a.Filename == b.Filename && a.Offset < b.Offset
	})
	return uses, nil
}

// CrossFunc is a function or a method of a package with a use of a declaration of another
// package of the module.
type CrossFunc struct {
	Name string // F or T.M
	// Uses is the number of these uses, and Lost of the ones whose declaration has no model.
	Uses, Lost int
	// InModel tells if the model of the package has the function, when another package
	// imports it: so the function translates, and each function and type that it uses.
	InModel bool
	Why     string // why it has not
}

// CrossFuncs gives these functions of the package in dir, by name, from its uses (CrossUses). A
// loop needs a //lean:decreases line here as everywhere, so a function without one is not in
// the model. It is for cmd/multipkg, and the translation does not use it.
func CrossFuncs(dir string, opts Options, uses []CrossUse) ([]CrossFunc, error) {
	byName := map[string]*CrossFunc{}
	for _, u := range uses {
		if u.In == "" || u.In == "init" || u.In == "_" {
			continue // no package can use it, and there can be more than one
		}
		f := byName[u.In]
		if f == nil {
			f = &CrossFunc{Name: u.In}
			byName[u.In] = f
		}
		f.Uses++
		if u.Why != "" {
			f.Lost++
		}
	}
	if len(byName) == 0 {
		return nil, nil
	}
	opts.Imported, opts.All = true, false
	res, err := Dir(dir, opts)
	var out []CrossFunc
	for _, name := range slices.Sorted(maps.Keys(byName)) {
		f := byName[name]
		switch {
		case err != nil:
			f.Why, _, _ = strings.Cut("its package does not translate: "+err.Error(), "\n")
		case res.kept[name]:
			f.InModel = true
		case res.why[name] != "":
			f.Why = res.why[name]
		default:
			f.Why = "it is not in the model"
		}
		out = append(out, *f)
	}
	return out, nil
}

// notInModel says why the model of its package does not have obj, a type or a
// function with the name key there, or is "".
func (t *translator) notInModel(obj types.Object, key string) string {
	m := t.depModelOf(obj)
	switch {
	case m.err != nil:
		first, _, _ := strings.Cut(m.err.Error(), "\n")
		return "its package does not translate: " + first
	case m.kept[key]:
		return ""
	case m.why[key] != "":
		return m.why[key]
	}
	if _, ok := obj.(*types.TypeName); ok && types.IsInterface(obj.Type()) {
		return "an interface of another package"
	}
	return fmt.Sprintf("%s is not in the model", key)
}
