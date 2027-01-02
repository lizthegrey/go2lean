package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
)

// Embedded structs (issue #357): a field that embeds a struct of the package
// gets its own name, `type T struct { S }` is `type T struct { S S }`, and x.f
// with a promoted field f is x.S.f. Every later check then sees the whole path
// of a place, so x.f and &x.S are the same memory for the rules of shared memory.
//
// That is the same program only if S has no methods. The methods of an
// embedded type are methods of T too, which the types of an interface and fmt
// can see. For an embedded error, or an embedded pointer *S to a type of the
// package, T gets a wrapper for each such method (promote, issue #1630):
//
//	func (t T) Error() string { return t.error.Error() }
//
// The wrapper panics where the promoted method does. The //lean:requires of the
// wrapper says that the embedded value is not nil, if the method needs that: for
// Error, for a method with a value receiver, and for one that says so itself.

// embedLowering is what lowerEmbedded changed.
type embedLowering struct {
	// pkg is the package before the change, which gives the promoted fields of
	// a contract.
	pkg  *types.Package
	info *types.Info
	// fields are the positions of the fields that got a name.
	fields map[token.Pos]bool
	// wrappers are the methods that promote wrote, by their name.
	wrappers map[*ast.Ident]bool
}

// wrapper tells if fd is a method that promote wrote.
func (l *embedLowering) wrapper(fd *ast.FuncDecl) bool {
	return l != nil && l.wrappers[fd.Name]
}

// lowerEmbedded names the embedded structs of the files, and gives the function
// that takes the names away. The caller type-checks the new code. It gives nil
// if there is no change. With methods it also names the embedded errors and
// pointers, and writes the wrappers.
func lowerEmbedded(pkg *types.Package, info *types.Info, files []*ast.File, methods bool) (*embedLowering, func()) {
	l := &embedLowering{pkg: pkg, info: info, fields: map[token.Pos]bool{}, wrappers: map[*ast.Ident]bool{}}
	var undo []func()
	if methods {
		undo = l.promote(files)
	}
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
		undo = append(undo, namePromoted(pkg, info, file, l.fields)...)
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

// nameResult declares name for result i of fd in pkg, the package before a change, so that
// a contract can use it there.
func nameResult(pkg *types.Package, info *types.Info, fd *ast.FuncDecl, name string, i int) {
	fn, _ := info.Defs[fd.Name].(*types.Func)
	if scope := info.Scopes[fd.Type]; fn != nil && scope != nil {
		scope.Insert(types.NewVar(token.NoPos, pkg, name, fn.Type().(*types.Signature).Results().At(i).Type()))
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
// package cannot name stays as it is. So does a promoted method, unless each
// embedded field of the path is one of fields, or of another package that is not
// the standard library: x.M() is x.S.M() then.
func namePromoted(pkg *types.Package, info *types.Info, n ast.Node, fields map[token.Pos]bool) (undo []func()) {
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
		if sel == nil || sel.Kind() == types.MethodExpr || len(sel.Index()) == 1 {
			return true
		}
		e, ty := x.X, sel.Recv()
		for _, i := range sel.Index()[:len(sel.Index())-1] {
			if p, ok := ty.Underlying().(*types.Pointer); ok {
				ty = p.Elem()
			}
			f := ty.Underlying().(*types.Struct).Field(i)
			if !f.Exported() && f.Pkg() != pkg || sel.Kind() == types.MethodVal && !fields[f.Pos()] && (f.Pkg() == pkg || f.Pkg() == nil || isStdPath(f.Pkg().Path())) {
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

// hiddenPromotion gives the reason if sel is a field or a method that a struct of
// another package promotes from an embedded field that pkg cannot name: the model
// has it only there.
func hiddenPromotion(sel *types.Selection, pkg *types.Package) string {
	if sel == nil || len(sel.Index()) == 1 || sel.Obj().Pkg() == pkg || sel.Obj().Pkg() == nil {
		return ""
	}
	if sel.Kind() != types.FieldVal {
		if sel.Kind() == types.MethodExpr && !isStdPath(sel.Obj().Pkg().Path()) {
			return "a method expression of the promoted method " + sel.Obj().Name()
		}
		ty := sel.Recv()
		for _, i := range sel.Index()[:len(sel.Index())-1] {
			if p, ok := ty.Underlying().(*types.Pointer); ok {
				ty = p.Elem()
			}
			f := ty.Underlying().(*types.Struct).Field(i)
			if !f.Exported() && f.Pkg() != pkg && !isStdPath(f.Pkg().Path()) {
				return "the method " + sel.Obj().Name() + ", promoted from an embedded field that this package cannot name"
			}
			ty = f.Type()
		}
		return ""
	}
	return "the field " + sel.Obj().Name() + ", promoted from an embedded field that this package cannot name"
}

// isEmbedded tells if v is an embedded field in the source.
func (t *translator) isEmbedded(v *types.Var) bool {
	return v.Embedded() || t.embedLow != nil && t.embedLow.fields[v.Pos()]
}

// named gives the positions of the fields that got a name.
func (l *embedLowering) named() map[token.Pos]bool {
	if l == nil {
		return nil
	}
	return l.fields
}

// promote names each embedded error and pointer of the structs of the files and
// writes the methods that the struct gets from it, and gives the functions that
// undo that. A struct stays as it is if it has another embedded type with
// methods, if an embedded type can hold or give a value of the struct, or if a
// method cannot be written (wrappersOf).
func (l *embedLowering) promote(files []*ast.File) (undo []func()) {
	if l.pkg.Scope().Lookup("nil") != nil || l.pkg.Scope().Lookup("string") != nil || l.pkg.Scope().Lookup("error") != nil {
		return nil // the wrappers use these names
	}
	decls := map[types.Object]*ast.FuncDecl{}
	in := map[*ast.FuncDecl]*ast.File{}
	shared := map[*types.Var]int{} // the types that have a field, by its declaration
	for _, file := range files {
		ast.Inspect(file, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncDecl:
				decls[l.info.Defs[n.Name]], in[n] = n, file
			case *ast.TypeSpec:
				tn, _ := l.info.Defs[n.Name].(*types.TypeName)
				if tn == nil || tn.IsAlias() {
					return true
				}
				// type U T has the fields of T, and would lose their methods.
				if st, ok := tn.Type().Underlying().(*types.Struct); ok {
					for i := range st.NumFields() {
						shared[st.Field(i)]++
					}
				}
			}
			return true
		})
	}
	for _, file := range files {
		for _, d := range file.Decls {
			gd, ok := d.(*ast.GenDecl)
			if !ok || gd.Tok != token.TYPE {
				continue
			}
			for _, s := range gd.Specs {
				ts := s.(*ast.TypeSpec)
				st, ok := ts.Type.(*ast.StructType)
				if !ok || ts.Assign.IsValid() || ts.TypeParams != nil {
					continue
				}
				var fields []*ast.Field
				ids := map[*ast.Field]*ast.Ident{}
				ok = true
				for _, f := range st.Fields.List {
					if len(f.Names) > 0 {
						continue
					}
					if id, isID := f.Type.(*ast.Ident); isID && plainStruct(l.pkg, l.info.Uses[id]) {
						continue
					}
					id := l.promotes(f.Type)
					v, _ := l.info.Defs[id].(*types.Var)
					if id == nil || v == nil || shared[v] != 1 || holdsType(v.Type(), l.info.Defs[ts.Name].(*types.TypeName), map[types.Type]bool{}) {
						ok = false
						break
					}
					fields, ids[f] = append(fields, f), id
				}
				if !ok || len(fields) == 0 {
					continue
				}
				wrappers, ok := l.wrappersOf(ts, decls)
				if !ok {
					continue
				}
				for _, f := range fields {
					id := ids[f]
					f.Names = []*ast.Ident{{Name: id.Name, NamePos: id.Pos()}}
					l.fields[id.Pos()] = true
					undo = append(undo, func() { f.Names = nil })
				}
				for _, w := range wrappers {
					l.wrappers[w.fd.Name] = true
					// The types of the parameters are those of the source: the
					// names of its imports are right only in its file.
					to := file
					if w.src != nil {
						to = in[w.src]
					}
					old := to.Decls
					to.Decls = append(to.Decls[:len(to.Decls):len(to.Decls)], w.fd)
					undo = append(undo, func() { to.Decls = old })
				}
			}
		}
	}
	slices.Reverse(undo) // the last list of declarations first
	return undo
}

// promotes gives the name of the embedded type e if it is error, or a pointer to
// a type of the package that is not generic, or nil.
func (l *embedLowering) promotes(e ast.Expr) *ast.Ident {
	star, ptr := e.(*ast.StarExpr)
	if ptr {
		e = star.X
	}
	id, ok := e.(*ast.Ident)
	if !ok {
		return nil
	}
	tn, ok := l.info.Uses[id].(*types.TypeName)
	if !ok {
		return nil
	}
	if !ptr {
		if tn != types.Universe.Lookup("error") {
			return nil
		}
		return id
	}
	if n, ok := tn.Type().(*types.Named); !ok || tn.IsAlias() || tn.Pkg() != l.pkg || tn.Parent() != l.pkg.Scope() || n.TypeParams().Len() > 0 {
		return nil
	}
	return id
}

// promotedWrapper is a wrapper and the method that has the types of its parameters,
// or nil for the Error method of error.
type promotedWrapper struct {
	fd, src *ast.FuncDecl
}

// wrappersOf writes the methods that the struct ts gets from its embedded fields.
// It gives false if it cannot write one: a method of another package, or a method
// with a contract that the wrapper cannot have (needsNotNil).
func (l *embedLowering) wrappersOf(ts *ast.TypeSpec, decls map[types.Object]*ast.FuncDecl) (out []promotedWrapper, ok bool) {
	named := l.info.Defs[ts.Name].Type().(*types.Named)
	st := named.Underlying().(*types.Struct)
	byValue := types.NewMethodSet(named)
	ms := types.NewMethodSet(types.NewPointer(named))
	for i := range ms.Len() {
		sel := ms.At(i)
		if len(sel.Index()) == 1 {
			continue
		}
		fn := sel.Obj().(*types.Func)
		field := st.Field(sel.Index()[0])
		src := decls[fn]
		isErr := fn == types.Universe.Lookup("error").Type().Underlying().(*types.Interface).Method(0)
		if !isErr && src == nil {
			return nil, false
		}
		notNil := isErr
		if !isErr {
			if notNil, ok = needsNotNil(src); !ok {
				return nil, false
			}
		}
		// Each wrapper has a place of its own in the type, for the scope of its
		// contract: one for the signature, and one for the body, where the
		// scope of the receiver starts.
		at := ts.Pos() + token.Pos(2*len(out))
		if at+1 >= ts.End() {
			return nil, false
		}
		ident := func(name string) *ast.Ident { return &ast.Ident{NamePos: at, Name: name} }
		if byValue.Lookup(fn.Pkg(), fn.Name()) == nil {
			return nil, false // not so for an embedded pointer or interface
		}
		recv := "x"
		embedded := &ast.SelectorExpr{X: ident(recv), Sel: ident(field.Name())}
		call := &ast.CallExpr{Fun: &ast.SelectorExpr{X: embedded, Sel: ident(fn.Name())}, Lparen: at, Rparen: at}
		typ := &ast.FuncType{Func: at, Params: &ast.FieldList{Opening: at, Closing: at}}
		if isErr {
			typ.Results = &ast.FieldList{Opening: at, Closing: at, List: []*ast.Field{{Type: ident("string")}}}
		} else {
			for _, f := range src.Type.Params.List {
				for range max(1, len(f.Names)) {
					name := "p" + strconv.Itoa(len(call.Args))
					typ.Params.List = append(typ.Params.List, &ast.Field{Names: []*ast.Ident{ident(name)}, Type: f.Type})
					call.Args = append(call.Args, ident(name))
				}
				if _, ok := f.Type.(*ast.Ellipsis); ok {
					call.Ellipsis = at
				}
			}
			if src.Type.Results != nil {
				typ.Results = &ast.FieldList{Opening: at, Closing: at}
				for _, f := range src.Type.Results.List {
					for range max(1, len(f.Names)) {
						typ.Results.List = append(typ.Results.List, &ast.Field{Type: f.Type})
					}
				}
			}
		}
		var body ast.Stmt = &ast.ExprStmt{X: call}
		if typ.Results.NumFields() > 0 {
			body = &ast.ReturnStmt{Return: at, Results: []ast.Expr{call}}
		}
		var doc *ast.CommentGroup
		if conds := notNilPath(recv, st, sel.Index(), notNil); len(conds) > 0 {
			doc = &ast.CommentGroup{List: []*ast.Comment{{Slash: at, Text: "//lean:requires " + strings.Join(conds, " && ")}}}
		}
		out = append(out, promotedWrapper{src: src, fd: &ast.FuncDecl{
			Doc:  doc,
			Recv: &ast.FieldList{Opening: at, Closing: at, List: []*ast.Field{{Names: []*ast.Ident{ident(recv)}, Type: ident(ts.Name.Name)}}},
			Name: ident(fn.Name()),
			Type: typ,
			Body: &ast.BlockStmt{Lbrace: at + 1, List: []ast.Stmt{body}, Rbrace: at + 1},
		}})
	}
	return out, true
}

// checkPromotedCall reports a call of a method that hiddenPromotion refuses.
func (t *translator) checkPromotedCall(c *ast.CallExpr) {
	if s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if why := hiddenPromotion(t.info.Selections[s], t.pkg); why != "" {
			t.unsupported(c, why)
		}
	}
}

// needsNotNil tells if a wrapper that calls the method fd needs an embedded pointer
// that is not nil. It gives false for ok if the contract of fd needs more than
// that, or says more about a panic: the wrapper does not have it.
func needsNotNil(fd *ast.FuncDecl) (needs, ok bool) {
	recv := fd.Recv.List[0]
	_, ptr := ast.Unparen(recv.Type).(*ast.StarExpr)
	if fd.Doc != nil {
		for _, c := range fd.Doc.List {
			switch kind, text, is := cutDirective(c); {
			case !is || kind == "ensures":
			case kind == "requires" && ptr && len(recv.Names) == 1 && isNotNil(strings.TrimSpace(text), recv.Names[0].Name):
				needs = true
			default:
				return false, false
			}
		}
	}
	return needs || !ptr, true
}

// notNilPath says that each embedded value on the path index from the struct st is
// not nil: the last one, which has the method, only with last.
func notNilPath(x string, st *types.Struct, index []int, last bool) (out []string) {
	for n, i := range index[:len(index)-1] {
		f := st.Field(i)
		x += "." + f.Name()
		switch u := f.Type().Underlying().(type) {
		case *types.Pointer:
			st, _ = u.Elem().Underlying().(*types.Struct)
		case *types.Struct:
			st = u
			continue
		}
		if last || n < len(index)-2 {
			out = append(out, x+" != nil")
		}
	}
	return out
}
