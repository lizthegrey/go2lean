package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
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
	for id, obj := range t.usesInCode() {
		if !t.isDep(obj.Pkg()) || slices.ContainsFunc(checks, func(s *ast.ValueSpec) bool { return s.Pos() <= id.Pos() && id.Pos() < s.End() }) {
			continue
		}
		u := CrossUse{Pos: t.fset.Position(id.Pos()), Name: obj.Pkg().Name() + "." + obj.Name()}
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
