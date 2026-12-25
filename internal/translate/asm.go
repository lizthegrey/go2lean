package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

// Functions with no body, as those in assembly.

const noEscapeLine = "//go:noescape"

// hasNoEscape tells if the function has a //go:noescape line of its own.
func hasNoEscape(fd *ast.FuncDecl) bool {
	return fd.Doc != nil && slices.ContainsFunc(fd.Doc.List, func(c *ast.Comment) bool { return c.Text == noEscapeLine })
}

// noEscape tells if the function fd has no body, and a //go:noescape line that
// promises what the body, in assembly, does with the parameter p: "the function
// does not allow any of the pointers passed as arguments to escape into the
// heap or into the values returned from the function". So it can write the
// memory of p, but the memory has no second name after the call. The promise
// says nothing of a uintptr, or of a pointer in the memory of p, so p must be a
// slice of, or a pointer to, values with no pointer in them.
func (t *translator) noEscape(fd *ast.FuncDecl, p *types.Var) bool {
	if fd.Body != nil || !hasNoEscape(fd) {
		return false
	}
	switch u := p.Type().Underlying().(type) {
	case *types.Slice:
		return noPointer(u.Elem())
	case *types.Pointer:
		return noPointer(u.Elem())
	}
	return false
}

// noPointer tells if a value of type ty is numbers and booleans only.
func noPointer(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsNumeric|types.IsBoolean) != 0 && u.Kind() != types.Uintptr
	case *types.Array:
		return noPointer(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			if !noPointer(u.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

// lowerAsm gives a body to each function with no body that has
// //lean:trusted: a call of a new function, with no body and the same
// signature. So
//
//	//go:noescape
//	//lean:trusted
//	func block(dst []byte) int
//
// is the same to go2lean as a trusted function that calls the assembly, and
// the program does not need one: Go does not inline each such function. The
// caller type-checks the result, and calls undo if that fails. undo is nil if
// there is no such function.
func lowerAsm(files []*ast.File) (undo func()) {
	names := map[string]bool{}
	for _, file := range files {
		ast.Inspect(file, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				names[id.Name] = true
			}
			return true
		})
	}
	var fds []*ast.FuncDecl
	decls := map[*ast.File][]ast.Decl{}
	for _, file := range files {
		old := file.Decls
		for _, d := range old {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body != nil || fd.Recv != nil || fd.Type.TypeParams != nil || !docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			at := fd.End()
			ident := func(name string) *ast.Ident { return &ast.Ident{NamePos: at, Name: name} }
			call := &ast.CallExpr{Lparen: at, Rparen: at}
			params, named := &ast.FieldList{}, true
			for _, field := range fd.Type.Params.List {
				named = named && len(field.Names) > 0
				for _, id := range field.Names {
					named = named && id.Name != "_"
					call.Args = append(call.Args, ident(id.Name))
					params.List = append(params.List, &ast.Field{Type: field.Type})
				}
				if _, ok := field.Type.(*ast.Ellipsis); ok {
					call.Ellipsis = at
				}
			}
			if !named {
				continue // an error later: a function with no body
			}
			name := fd.Name.Name + "Asm"
			for names[name] {
				name += "_"
			}
			names[name] = true
			call.Fun = ident(name)
			asm := &ast.FuncDecl{Name: ident(name), Type: &ast.FuncType{Func: at, Params: params}}
			var body ast.Stmt = &ast.ExprStmt{X: call}
			if fd.Type.Results.NumFields() > 0 {
				body = &ast.ReturnStmt{Return: at, Results: []ast.Expr{call}}
				asm.Type.Results = &ast.FieldList{}
				for _, field := range fd.Type.Results.List {
					for range max(1, len(field.Names)) {
						asm.Type.Results.List = append(asm.Type.Results.List, &ast.Field{Type: field.Type})
					}
				}
			}
			if hasNoEscape(fd) {
				asm.Doc = &ast.CommentGroup{List: []*ast.Comment{{Slash: at, Text: noEscapeLine}}}
			}
			fd.Body = &ast.BlockStmt{Lbrace: at, List: []ast.Stmt{body}, Rbrace: at}
			fds = append(fds, fd)
			if decls[file] == nil {
				decls[file] = old
			}
			file.Decls = append(slices.Clip(file.Decls), asm)
		}
	}
	if fds == nil {
		return nil
	}
	return func() {
		for file, old := range decls {
			file.Decls = old
		}
		for _, fd := range fds {
			fd.Body = nil
		}
	}
}
