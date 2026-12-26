package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Embedded structs (issue #357): a field that embeds a struct of the package
// gets its own name, `type T struct { S }` is `type T struct { S S }`, and x.f
// with a promoted field f is x.S.f. Every later check then sees the whole path
// of a place, so x.f and &x.S are the same memory for the rules of shared memory.
//
// That is the same program only if S has no methods. The methods of an
// embedded type are methods of T too, which the types of an interface and fmt
// can see.

// embedLowering is what lowerEmbedded changed.
type embedLowering struct {
	// pkg is the package before the change, which gives the promoted fields of
	// a contract.
	pkg  *types.Package
	info *types.Info
	// fields are the positions of the fields that got a name.
	fields map[token.Pos]bool
}

// lowerEmbedded names the embedded structs of the files, and gives the function
// that takes the names away. The caller type-checks the new code. It gives nil
// if there is no change.
func lowerEmbedded(pkg *types.Package, info *types.Info, files []*ast.File) (*embedLowering, func()) {
	l := &embedLowering{pkg: pkg, info: info, fields: map[token.Pos]bool{}}
	var undo []func()
	for _, file := range files {
		for _, d := range file.Decls {
			gd, ok := d.(*ast.GenDecl)
			if !ok || gd.Tok != token.TYPE {
				continue
			}
			for _, s := range gd.Specs {
				st, ok := s.(*ast.TypeSpec).Type.(*ast.StructType)
				if !ok {
					continue
				}
				for _, f := range st.Fields.List {
					if id, ok := f.Type.(*ast.Ident); ok && len(f.Names) == 0 && plainStruct(pkg, info.Uses[id]) {
						f.Names = []*ast.Ident{{Name: id.Name, NamePos: id.Pos()}}
						l.fields[id.Pos()] = true
						undo = append(undo, func() { f.Names = nil })
					}
				}
			}
		}
	}
	for _, file := range files {
		undo = append(undo, namePromoted(pkg, info, file)...)
	}
	if len(undo) == 0 {
		return nil, nil
	}
	return l, func() {
		for _, u := range undo {
			u()
		}
	}
}

// nameResult declares name for result i of fd in the package before the change,
// so that a contract can use it there.
func (l *embedLowering) nameResult(fd *ast.FuncDecl, name string, i int) {
	fn, _ := l.info.Defs[fd.Name].(*types.Func)
	if scope := l.info.Scopes[fd.Type]; fn != nil && scope != nil {
		scope.Insert(types.NewVar(token.NoPos, l.pkg, name, fn.Type().(*types.Signature).Results().At(i).Type()))
	}
}

// plainStruct tells if obj is a struct type of the package with no methods, not
// even of a pointer to it or of a field that it embeds.
func plainStruct(pkg *types.Package, obj types.Object) bool {
	tn, ok := obj.(*types.TypeName)
	if !ok || tn.IsAlias() || tn.Pkg() != pkg || tn.Parent() != pkg.Scope() {
		return false
	}
	_, ok = tn.Type().Underlying().(*types.Struct)
	return ok && types.NewMethodSet(types.NewPointer(tn.Type())).Len() == 0
}

// namePromoted writes each promoted field in n with the embedded fields before
// it, and gives the functions that undo that. A path with a field that the
// package cannot name stays as it is.
func namePromoted(pkg *types.Package, info *types.Info, n ast.Node) (undo []func()) {
	ast.Inspect(n, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok {
			id := identOf(c.Fun)
			if s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
				id = s.Sel
			}
			if o, ok := info.Uses[id].(*types.Builtin); ok && o.Name() == "Offsetof" {
				return false // the offset is that in the outer struct: the type check fails
			}
		}
		x, ok := n.(*ast.SelectorExpr)
		if !ok {
			return true
		}
		sel := info.Selections[x]
		if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) == 1 {
			return true
		}
		e, ty := x.X, sel.Recv()
		for _, i := range sel.Index()[:len(sel.Index())-1] {
			if p, ok := ty.Underlying().(*types.Pointer); ok {
				ty = p.Elem()
			}
			f := ty.Underlying().(*types.Struct).Field(i)
			if !f.Exported() && f.Pkg() != pkg {
				return true
			}
			name := &ast.Ident{Name: f.Name(), NamePos: x.Sel.End() - token.Pos(len(f.Name()))}
			e, ty = &ast.SelectorExpr{X: e, Sel: name}, f.Type()
		}
		old := x.X
		x.X = e
		undo = append(undo, func() { x.X = old })
		return true
	})
	return undo
}

// hiddenPromotion gives the reason if sel is a field that a struct of another
// package promotes from an embedded field that pkg cannot name: the model has
// the field only there.
func hiddenPromotion(sel *types.Selection, pkg *types.Package) string {
	if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) == 1 || sel.Obj().Pkg() == pkg {
		return ""
	}
	return "the field " + sel.Obj().Name() + ", promoted from an embedded field that this package cannot name"
}

// isEmbedded tells if v is an embedded field in the source.
func (t *translator) isEmbedded(v *types.Var) bool {
	return v.Embedded() || t.embedLow != nil && t.embedLow.fields[v.Pos()]
}
