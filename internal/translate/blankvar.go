package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// Package-level variables with no name.
//
// `var _ I = (*T)(nil)` asks the compiler if *T implements I. No code can read the
// variable, and its value runs no code, so it means nothing for a proof. The model has no
// part for it, also if go2lean cannot translate I, T or the value.

// dropCompileChecks takes the declarations of compileCheck out of the files.
func (t *translator) dropCompileChecks() {
	for _, f := range t.files {
		var decls []ast.Decl
		for _, d := range f.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok || g.Tok != token.VAR {
				decls = append(decls, d)
				continue
			}
			var specs []ast.Spec
			for _, s := range g.Specs {
				if !t.compileCheck(g, s.(*ast.ValueSpec)) {
					specs = append(specs, s)
				}
			}
			if len(specs) == len(g.Specs) {
				decls = append(decls, d)
			} else if len(specs) > 0 {
				c := *g
				c.Specs = specs
				decls = append(decls, &c)
			}
		}
		f.Decls = decls
	}
}

// compileCheck tells if s, a specification of the declaration g, has only the name _ and
// values that run no code, and no directive.
func (t *translator) compileCheck(g *ast.GenDecl, s *ast.ValueSpec) bool {
	for _, n := range s.Names {
		if n.Name != "_" {
			return false
		}
	}
	for _, doc := range []*ast.CommentGroup{g.Doc, s.Doc, s.Comment} {
		if doc == nil {
			continue
		}
		for _, c := range doc.List {
			if strings.HasPrefix(c.Text, "//go:") || strings.HasPrefix(c.Text, "//lean:") {
				return false
			}
		}
	}
	for _, v := range s.Values {
		if !t.runsNoCode(v) {
			return false
		}
	}
	return true
}

// runsNoCode tells if the value of e calls no function and cannot panic: a constant, nil,
// new(T), a composite literal that is not a map, its address, or a conversion of one.
func (t *translator) runsNoCode(e ast.Expr) bool {
	if tv := t.info.Types[e]; tv.Value != nil || tv.IsNil() {
		return true
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		return t.runsNoCode(e.X)
	case *ast.UnaryExpr:
		lit, ok := ast.Unparen(e.X).(*ast.CompositeLit)
		return ok && e.Op == token.AND && t.runsNoCode(lit)
	case *ast.CompositeLit:
		if ty := t.info.Types[e].Type; ty == nil || isMap(ty) {
			return false // two equal keys of an interface type panic
		}
		for _, x := range e.Elts {
			if kv, ok := x.(*ast.KeyValueExpr); ok {
				x = kv.Value
			}
			if !t.runsNoCode(x) {
				return false
			}
		}
		return true
	case *ast.CallExpr:
		fun := t.info.Types[e.Fun]
		if fun.IsBuiltin() {
			id, ok := ast.Unparen(e.Fun).(*ast.Ident)
			return ok && id.Name == "new" && len(e.Args) == 1 && t.info.Types[e.Args[0]].IsType()
		}
		if !fun.IsType() || len(e.Args) != 1 || !t.runsNoCode(e.Args[0]) {
			return false
		}
		// A conversion of a slice to an array, or to a pointer to one, can panic.
		to := fun.Type.Underlying()
		if p, ok := to.(*types.Pointer); ok {
			to = p.Elem().Underlying()
		}
		_, array := to.(*types.Array)
		return !array
	}
	return false
}

// compileChecks gives the declarations of compileCheck.
func (t *translator) compileChecks() (out []*ast.ValueSpec) {
	for _, f := range t.files {
		for _, d := range f.Decls {
			if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.VAR {
				for _, s := range g.Specs {
					if vs := s.(*ast.ValueSpec); t.compileCheck(g, vs) {
						out = append(out, vs)
					}
				}
			}
		}
	}
	return out
}
