package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"sort"
	"strings"
)

// NeedsResult is what go2lean needs gets from one package.
type NeedsResult struct {
	// Errors are the translation errors, in the order of their positions.
	Errors []*Error
	// Funcs are the functions and methods with a body, in the order of
	// the files, with what stops each from translating.
	Funcs []FuncStatus
	// Gen is the Lean text of the translated declarations (also when there
	// are errors: it holds the declarations that translated), so that
	// needs can say which library models the code reaches (issue #558).
	Gen string
}

// FuncStatus is the state of one function of a package.
type FuncStatus struct {
	// Name is the name of the function, or T.M for a method.
	Name string
	Pos  token.Position
	// Trusted says that the function has //lean:trusted: the model has no
	// body for it, and the contract is an axiom.
	Trusted bool
	// Blockers are the errors inside the function (its contract and its
	// body), with no cascade, in the order of the positions, and then the
	// errors of the types and the variables of the package that it uses
	// (issue #746). The function does not translate if there is one.
	Blockers []*Error
	// Calls are the functions of the package that the body names, as in Name. The model leaves
	// out a function that uses one that does not translate. A trusted function has none.
	Calls []string
}

// Needs translates the Go package in dir, as Dir does, and gives all the
// translation errors, in the order of their positions. Each error of kind
// NoModel is a library call that has no model, and each error of kind
// Unsupported is a construct that the translator does not support. It is
// for go2lean needs.
//
// The error is not nil only if the package cannot be read, parsed or
// type-checked, or if the translator fails.
func Needs(dir string, opts Options) ([]*Error, error) {
	r, err := NeedsPackage(dir, opts)
	if err != nil {
		return nil, err
	}
	return r.Errors, nil
}

// NeedsPackage is Needs with the state of each function of the package. A
// name that has no value because an earlier error of its function left out
// the statement that sets it is a cascade: its error has Cause set, and it
// is not a blocker of the function.
func NeedsPackage(dir string, opts Options) (res *NeedsResult, err error) {
	srcs, err := readDir(dir)
	if err != nil {
		return nil, err
	}
	opts.Dir, opts.survey = dir, true
	t, err := check(srcs, opts)
	if err != nil {
		return nil, err
	}
	defer func() {
		if r := recover(); r != nil {
			res, err = nil, t.internalError(r)
		}
	}()
	t.run()
	// A declaration can be translated more than one time (for example, the
	// instances of a generic function), so the same error can come again.
	seen := map[string]bool{}
	var errs []*Error
	for _, e := range t.errs {
		if k := e.Error(); !seen[k] {
			seen[k] = true
			errs = append(errs, e)
		}
	}
	sortErrors(errs)
	return &NeedsResult{Errors: errs, Funcs: t.funcStatuses(errs), Gen: t.genText}, nil
}

// funcStatuses gives the state of each function with a body, and sets Cause
// of the cascade errors of errs, which are sorted.
func (t *translator) funcStatuses(errs []*Error) []FuncStatus {
	var out []FuncStatus
	used := t.declErrors(errs)
	for _, f := range t.files {
		start := t.fset.Position(f.Pos())
		if start.Filename == builtinsFile {
			continue
		}
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			from := fd.Pos()
			if fd.Doc != nil {
				from = fd.Doc.Pos() // the contract is in the comment
			}
			lo, hi := t.fset.Position(from), t.fset.Position(fd.End())
			fs := FuncStatus{Name: fd.Name.Name, Pos: t.fset.Position(fd.Pos())}
			if fd.Recv != nil && len(fd.Recv.List) == 1 {
				fs.Name = declRecvName(fd.Recv.List[0].Type) + "." + fs.Name
			}
			for _, dir := range t.directives(fd.Doc) {
				if dir.kind == "trusted" {
					fs.Trusted = true
				}
			}
			var cause *Error
			for _, e := range errs {
				if e.Pos.Filename != lo.Filename || e.Pos.Offset < lo.Offset || e.Pos.Offset > hi.Offset {
					continue
				}
				if e.Kind == Unsupported && strings.HasPrefix(e.Name, "the name ") && cause != nil {
					e.Cause = cause
					continue
				}
				// A measure that is missing leaves no name without a value.
				if cause == nil && e.Msg != noMeasure {
					cause = e
				}
				fs.Blockers = append(fs.Blockers, e)
			}
			fs.Blockers = append(fs.Blockers, used(fd)...)
			if !fs.Trusted {
				ast.Inspect(fd.Body, func(n ast.Node) bool {
					if id, ok := n.(*ast.Ident); ok {
						if fn, ok := t.info.Uses[id].(*types.Func); ok && fn.Pkg() == t.pkg {
							if key := funcKey(fn.Origin()); !slices.Contains(fs.Calls, key) {
								fs.Calls = append(fs.Calls, key)
							}
						}
					}
					return true
				})
			}
			out = append(out, fs)
		}
	}
	return out
}

// declErrors gives a function that finds the errors of the types, the variables and the
// constants of the package that a declaration uses, also through another one: the function
// Size of a Queue does not translate if the type Queue does not.
func (t *translator) declErrors(errs []*Error) func(ast.Node) []*Error {
	specs := map[types.Object]ast.Spec{}
	own := map[ast.Spec][]*Error{}
	for _, f := range t.files {
		for _, d := range f.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok {
				continue
			}
			for _, s := range g.Specs {
				switch s := s.(type) {
				case *ast.TypeSpec:
					specs[t.info.Defs[s.Name]] = s
				case *ast.ValueSpec:
					for _, id := range s.Names {
						specs[t.info.Defs[id]] = s
					}
				default:
					continue
				}
				lo, hi := t.fset.Position(s.Pos()), t.fset.Position(s.End())
				for _, e := range errs {
					if e.Pos.Filename == lo.Filename && e.Pos.Offset >= lo.Offset && e.Pos.Offset <= hi.Offset {
						own[s] = append(own[s], e)
					}
				}
			}
		}
	}
	return func(n ast.Node) (out []*Error) {
		if len(own) == 0 {
			return nil
		}
		seen, met := map[ast.Spec]bool{}, map[types.Type]bool{}
		var look func(n ast.Node)
		use := func(o types.Object) {
			if s := specs[o]; s != nil && !seen[s] {
				seen[s] = true
				out = append(out, own[s]...)
				look(s)
			}
		}
		// As the scope, which does not reach the type of such a field from its struct.
		hasField := func(ty types.Type, f *types.Var) bool {
			n, ok := ty.(*types.Named)
			return !ok || n.Obj().Pkg() != t.pkg || !t.omitNamed(n.Origin().Obj(), f.Origin())
		}
		look = func(n ast.Node) {
			ts, _ := n.(*ast.TypeSpec)
			ast.Inspect(n, func(n ast.Node) bool {
				if ts != nil && t.omittedField(ts, n) {
					return false
				}
				if id, ok := n.(*ast.Ident); ok {
					use(t.info.Uses[id])
				}
				if e, ok := n.(ast.Expr); ok && (ts == nil || e != ts.Type) { // the walk has its fields
					// The type of x in x := make() has no name here.
					if ty := t.info.Types[e].Type; ty != nil && !met[ty] {
						met[ty] = true
						typesInFields(ty, hasField, func(ty types.Type) {
							if n, ok := types.Unalias(ty).(*types.Named); ok {
								use(n.Origin().Obj())
							}
						})
					}
				}
				return true
			})
		}
		look(n)
		sortErrors(out)
		return out
	}
}

// declRecvName gives the type name of a receiver: T for T, *T and T[P].
func declRecvName(e ast.Expr) string {
	for {
		switch x := e.(type) {
		case *ast.StarExpr:
			e = x.X
		case *ast.ParenExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.IndexListExpr:
			e = x.X
		case *ast.Ident:
			return x.Name
		default:
			return "?"
		}
	}
}

// sortErrors sorts errors by their positions, and two errors at one
// position by their messages, so that the output of go2lean needs is the
// same from run to run even if a check records its errors in the order of
// a Go map.
func sortErrors(errs []*Error) {
	sort.SliceStable(errs, func(i, j int) bool {
		a, b := errs[i].Pos, errs[j].Pos
		if a.Filename != b.Filename {
			return a.Filename < b.Filename
		}
		if a.Line != b.Line {
			return a.Line < b.Line
		}
		if a.Column != b.Column {
			return a.Column < b.Column
		}
		return errs[i].Error() < errs[j].Error()
	})
}
