package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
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
	if holdsNumbers(p.Type()) {
		return true
	}
	fn := t.funcObj(fd)
	why, ok := t.samePointers()[fn]
	return ok && why == "" && holdsPlain(p.Type(), 4) &&
		!slices.ContainsFunc(slices.Collect(fn.Type().(*types.Signature).Results().Variables()), func(r *types.Var) bool { return !noPointer(r.Type()) })
}

// hasSamePointers tells if the function has the //lean:same_pointers line, which
// is only for a trusted one.
func hasSamePointers(fd *ast.FuncDecl) bool {
	return docHas(fd.Doc, "//lean:trusted") && docHas(fd.Doc, "//lean:same_pointers")
}

// samePointers has the functions with no body that a function with
// //lean:same_pointers calls. The line promises what //go:noescape does not
// say: the assembly leaves each slice and pointer in the memory of its
// arguments as it is, and puts none of them in another place. This is about the
// calls in the functions with the line, and the uses of a parameter are the
// same for each call. So the value is "" for a function that only they can
// call, else it says why the line does not count.
func (t *translator) samePointers() map[*types.Func]string {
	if t.asmPointers != nil {
		return t.asmPointers
	}
	t.asmPointers = map[*types.Func]string{}
	shared := map[*types.Func]string{}
	for _, file := range t.files {
		for _, d := range file.Decls {
			fd, _ := d.(*ast.FuncDecl)
			ast.Inspect(d, func(n ast.Node) bool {
				if fd != nil && hasSamePointers(fd) {
					if c, ok := n.(*ast.CallExpr); ok {
						if fn := t.callee(c); fn != nil {
							if d := t.declOf(fn); d != nil && d.Body == nil {
								t.asmPointers[fn] = ""
							}
						}
					}
				} else if id, ok := n.(*ast.Ident); ok {
					if fn, ok := t.info.Uses[id].(*types.Func); ok && shared[fn] == "" {
						shared[fn] = "a package-level variable uses it too"
						if fd != nil {
							shared[fn] = fd.Name.Name + " uses it too, with no such line"
						}
					}
				}
				return true
			})
		}
	}
	for fn := range t.asmPointers {
		d := t.declOf(fn)
		switch {
		// One that lowerAsm made has a single position, and no other package has it.
		case fn.Exported() && d.Type.Func != d.Name.Pos():
			t.asmPointers[fn] = "it is exported, so another package can call it with no such line"
		case shared[fn] != "":
			t.asmPointers[fn] = shared[fn]
		}
	}
	return t.asmPointers
}

// holdsPlain tells if ty is a slice of, or a pointer to, values that are
// numbers, booleans, and slices of and pointers to such values, at most depth
// deep.
func holdsPlain(ty types.Type, depth int) bool {
	var plain func(ty types.Type, depth int) bool
	plain = func(ty types.Type, depth int) bool {
		if noPointer(ty) {
			return true
		}
		switch u := ty.Underlying().(type) {
		case *types.Array:
			return plain(u.Elem(), depth)
		case *types.Struct:
			for f := range u.Fields() {
				if !plain(f.Type(), depth) {
					return false
				}
			}
			return true
		case *types.Slice:
			return depth > 0 && plain(u.Elem(), depth-1)
		case *types.Pointer:
			return depth > 0 && plain(u.Elem(), depth-1)
		}
		return false
	}
	switch ty.Underlying().(type) {
	case *types.Slice, *types.Pointer:
		return plain(ty, depth)
	}
	return false
}

// holdsNumbers tells if ty is a slice of, or a pointer to, values that are
// numbers and booleans only.
func holdsNumbers(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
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
//
// With //lean:slice dst, the parameter dst *byte is a []byte in the model, and
// the body calls the assembly with &dst[0]. lowerElems changes the calls.
//
// With //lean:reads src, the body does not give src to the assembly, so the
// function writes the other arguments only. That is the meaning of its model: a
// call that changes src is GoError.pastLen, which no contract permits. So the
// axiom, which has no error in a call that the requires lines permit, says that
// src is the same, and a proof about any other call cannot use that.
func lowerAsm(info *types.Info, files []*ast.File) (undo func(), errs []*asmError) {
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
	elems, errs := lowerElems(info, files)
	fail := func(at ast.Node, format string, args ...any) {
		errs = append(errs, &asmError{at: at, msg: fmt.Sprintf(format, args...)})
	}
	for _, file := range files {
		old := file.Decls
		for _, d := range old {
			fd, ok := d.(*ast.FuncDecl)
			if !ok {
				continue
			}
			reads := namesIn(fd, "reads")
			switch {
			case len(reads) == 0:
			case fd.Body != nil || fd.Recv != nil || fd.Type.TypeParams != nil || !docHas(fd.Doc, "//lean:trusted"):
				fail(fd, "//lean:reads is permitted only on a function with no body that has //lean:trusted, and not on a method")
			case !hasNoEscape(fd):
				fail(fd, "//lean:reads needs a //go:noescape line: a function that keeps an argument can write it later")
			case docHas(fd.Doc, "//lean:may_panic") || docHas(fd.Doc, "//lean:on_panic"):
				fail(fd, "//lean:reads is not permitted with //lean:may_panic or //lean:on_panic: the contract does not say what the function wrote before a panic")
			}
			if fd.Body != nil || fd.Recv != nil || fd.Type.TypeParams != nil || !docHas(fd.Doc, "//lean:trusted") {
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
					star := elems.star[field]
					if line, ok := reads[id.Name]; ok {
						delete(reads, id.Name)
						ty := info.TypeOf(field.Type)
						if star != nil {
							ty = info.TypeOf(star)
						}
						if holdsNumbers(ty) {
							continue
						}
						fail(line, "//lean:reads %s: the parameter must be a slice of, or a pointer to, numbers and booleans", id.Name)
					}
					if star != nil {
						first := &ast.IndexExpr{X: ident(id.Name), Lbrack: at, Index: &ast.BasicLit{ValuePos: at, Kind: token.INT, Value: "0"}, Rbrack: at}
						call.Args = append(call.Args, &ast.UnaryExpr{OpPos: at, Op: token.AND, X: first})
						params.List = append(params.List, &ast.Field{Type: star})
						continue
					}
					call.Args = append(call.Args, ident(id.Name))
					if _, ok := field.Type.(*ast.Ellipsis); ok {
						call.Ellipsis = at
					}
					params.List = append(params.List, &ast.Field{Type: field.Type})
				}
			}
			for name, line := range reads {
				fail(line, "//lean:reads needs the names of parameters, such as //lean:reads src, table: %s has no parameter %q", fd.Name.Name, name)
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
		elems.undo()
		return nil, errs
	}
	return func() {
		elems.undo()
		for file, old := range decls {
			file.Decls = old
		}
		for _, fd := range fds {
			fd.Body = nil
		}
	}, errs
}

// namesIn gives the names in the //lean:kind lines of fd, as in //lean:slice
// dst, src, with the line of each.
func namesIn(fd *ast.FuncDecl, kind string) map[string]*ast.Comment {
	names := map[string]*ast.Comment{}
	if fd.Doc == nil {
		return names
	}
	for _, c := range fd.Doc.List {
		if k, rest, ok := cutDirective(c); ok && k == kind {
			for _, name := range strings.Split(rest, ",") {
				names[strings.TrimSpace(name)] = c
			}
		}
	}
	return names
}

// asmError is an error in a //lean:slice or //lean:reads line, or in a call of a function
// with no body. what and fix are for unsupportedFix; an error in a line has none.
type asmError struct {
	at             ast.Node
	what, msg, fix string
}

// loweredElems is what lowerElems changed: star has the type *T that a
// parameter had.
type loweredElems struct {
	star  map[*ast.Field]ast.Expr
	undos []func()
}

func (l *loweredElems) undo() {
	for _, f := range slices.Backward(l.undos) {
		f()
	}
}

// lowerElems is for the functions with no body, and //lean:trusted, that have
// a line such as //lean:slice dst. It says that dst, which has a type *T, points
// to the first element of a slice, and that the function uses no memory after
// the last one through it. In the model, dst has the type []T.
//
// Go has only the pointer, so each call must give &x[0], where x is a slice. In
//
//	n = block(&x[0])
//
// Go checks the index before the call, and the statement becomes
//
//	_ = x[0]
//	n = block(x)
//
// The call must be all of its statement, or its only value on the right, and
// the statement must have no other call, so that the order is the same.
//
// Without the line, a call with &x[0] is an error: in the model, the function
// could change only the one element.
func lowerElems(info *types.Info, files []*ast.File) (l *loweredElems, errs []*asmError) {
	l = &loweredElems{star: map[*ast.Field]ast.Expr{}}
	fail := func(at ast.Node, format string, args ...any) {
		errs = append(errs, &asmError{at: at, msg: fmt.Sprintf(format, args...)})
	}
	asm := map[types.Object]bool{}    // the functions with no body
	index := map[types.Object][]int{} // which arguments of one are slices
	for _, file := range files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if ok && fd.Body == nil {
				asm[info.Defs[fd.Name]] = true
			}
			if !ok || !docHas(fd.Doc, "//lean:slice") {
				continue
			}
			if fd.Body != nil || fd.Recv != nil || fd.Type.TypeParams != nil || !docHas(fd.Doc, "//lean:trusted") {
				fail(fd, "//lean:slice is permitted only on a function with no body that has //lean:trusted, and not on a method")
				continue
			}
			if fd.Name.IsExported() {
				fail(fd, "//lean:slice is not permitted on an exported function: a call in another package still gives a pointer to one element. Export a function that calls it")
				continue
			}
			names := namesIn(fd, "slice")
			var list []*ast.Field // with one name each
			var at []int
			n := 0
			for _, field := range fd.Type.Params.List {
				if len(field.Names) == 0 {
					list = append(list, field)
				}
				for _, id := range field.Names {
					f := &ast.Field{Names: []*ast.Ident{id}, Type: field.Type}
					if line, ok := names[id.Name]; ok {
						if star, ok := ast.Unparen(field.Type).(*ast.StarExpr); ok {
							f.Type = &ast.ArrayType{Lbrack: star.Star, Elt: star.X}
							l.star[f] = field.Type
							at = append(at, n)
						} else {
							fail(line, "//lean:slice %s: the parameter must have a type *T", id.Name)
						}
						delete(names, id.Name)
					}
					list = append(list, f)
					n++
				}
			}
			for name, line := range names {
				fail(line, "//lean:slice needs the names of parameters, such as //lean:slice dst, src: %s has no parameter %q", fd.Name.Name, name)
			}
			if at == nil {
				continue
			}
			old := fd.Type.Params
			fd.Type.Params = &ast.FieldList{Opening: old.Opening, List: list, Closing: old.Closing}
			l.undos = append(l.undos, func() { fd.Type.Params = old })
			index[info.Defs[fd.Name]] = at
		}
	}
	if len(asm) == 0 {
		return l, errs
	}
	done := map[*ast.Ident]bool{}
	// stmts gives list with the checks before the calls.
	stmts := func(list []ast.Stmt) []ast.Stmt {
		var out []ast.Stmt
		for _, s := range list {
			var e ast.Expr
			switch s := s.(type) {
			case *ast.ExprStmt:
				e = s.X
			case *ast.AssignStmt:
				if len(s.Rhs) == 1 {
					e = s.Rhs[0]
				}
			case *ast.ReturnStmt:
				if len(s.Results) == 1 {
					e = s.Results[0]
				}
			}
			call, _ := ast.Unparen(e).(*ast.CallExpr)
			if call == nil {
				out = append(out, s)
				continue
			}
			id, _ := ast.Unparen(call.Fun).(*ast.Ident)
			at := index[info.Uses[id]]
			if at == nil || !noOtherCall(info, s, call) {
				out = append(out, s)
				continue
			}
			args := slices.Clone(call.Args)
			var checks []ast.Stmt
			for _, i := range at {
				x := firstElem(info, args[i])
				if x == nil {
					errs = append(errs, &asmError{args[i], "an argument for a parameter with //lean:slice", "an argument for a parameter with //lean:slice that is not &x[0], where x is a variable or a field that is a slice",
						"Give a part of a slice a name first, as in y := x[i:], and then give &y[0]."})
					continue
				}
				pos := args[i].Pos()
				check := &ast.IndexExpr{X: copyPlace(x), Lbrack: pos, Index: &ast.BasicLit{ValuePos: pos, Kind: token.INT, Value: "0"}, Rbrack: pos}
				checks = append(checks, &ast.AssignStmt{Lhs: []ast.Expr{&ast.Ident{NamePos: pos, Name: "_"}}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{check}})
				args[i] = x
			}
			done[id] = true
			if len(checks) == len(at) {
				old := call.Args
				call.Args = args
				l.undos = append(l.undos, func() { call.Args = old })
				out = append(out, checks...)
			}
			out = append(out, s)
		}
		return out
	}
	for _, file := range files {
		ast.Inspect(file, func(n ast.Node) bool {
			var list *[]ast.Stmt
			switch n := n.(type) {
			case *ast.BlockStmt:
				list = &n.List
			case *ast.CaseClause:
				list = &n.Body
			case *ast.CommClause:
				list = &n.Body
			default:
				return true
			}
			if out := stmts(*list); len(out) != len(*list) {
				old := *list
				*list = out
				l.undos = append(l.undos, func() { *list = old })
			}
			return true
		})
	}
	for _, file := range files {
		ast.Inspect(file, func(n ast.Node) bool {
			if fd, ok := n.(*ast.FuncDecl); ok && docHas(fd.Doc, "//lean:trusted") {
				return false // go2lean takes the assembly to write all of the slice
			}
			call, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			var id *ast.Ident
			switch f := ast.Unparen(call.Fun).(type) {
			case *ast.Ident:
				id = f
			case *ast.SelectorExpr:
				id = f.Sel
			}
			if !asm[info.Uses[id]] {
				return true
			}
			for i, arg := range call.Args {
				u, ok := ast.Unparen(arg).(*ast.UnaryExpr)
				if !ok || u.Op != token.AND || slices.Contains(index[info.Uses[id]], i) {
					continue
				}
				if _, ok := ast.Unparen(u.X).(*ast.IndexExpr); ok {
					errs = append(errs, &asmError{arg, "a pointer to an element, given to a function with no body",
						"a pointer to an element, given to a function with no body: the function can use the elements after it, and the model has only the one",
						fmt.Sprintf("Name the parameter in a //lean:slice line of %s, call it in a //lean:trusted function that gets the slice, or give a pointer to the array.", id.Name)})
				}
			}
			return true
		})
		ast.Inspect(file, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && index[info.Uses[id]] != nil && !done[id] {
				errs = append(errs, &asmError{id, "a use of a function that has //lean:slice",
					fmt.Sprintf("a use of %s, which has //lean:slice, that is not a statement of its own with no other call", id.Name),
					fmt.Sprintf("Write n := %s(&x[0]) before the statement, and use n in it.", id.Name)})
			}
			return true
		})
	}
	return l, errs
}

// firstElem gives x if e is &x[0], where x is a slice and a variable or a field
// of one, or nil.
func firstElem(info *types.Info, e ast.Expr) ast.Expr {
	u, ok := ast.Unparen(e).(*ast.UnaryExpr)
	if !ok || u.Op != token.AND {
		return nil
	}
	ix, ok := ast.Unparen(u.X).(*ast.IndexExpr)
	if !ok {
		return nil
	}
	if lit, ok := ast.Unparen(ix.Index).(*ast.BasicLit); !ok || lit.Value != "0" {
		return nil
	}
	if tv := info.Types[ix.X]; tv.Type == nil {
		return nil
	} else if _, ok := tv.Type.Underlying().(*types.Slice); !ok {
		return nil
	}
	for x := ast.Unparen(ix.X); ; {
		switch y := x.(type) {
		case *ast.Ident:
			return ix.X
		case *ast.SelectorExpr:
			x = ast.Unparen(y.X)
		default:
			return nil
		}
	}
}

// noOtherCall tells if s has no call but call, other than of len, cap, min and max
// and conversions, and no other place where something can happen before it.
func noOtherCall(info *types.Info, s ast.Stmt, call *ast.CallExpr) bool {
	ok := true
	ast.Inspect(s, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.UnaryExpr:
			ok = ok && n.Op != token.ARROW
		case *ast.CallExpr:
			if n == call || info.Types[n.Fun].IsType() {
				break
			}
			id, _ := ast.Unparen(n.Fun).(*ast.Ident)
			b, _ := info.Uses[id].(*types.Builtin)
			ok = ok && b != nil && slices.Contains([]string{"len", "cap", "min", "max"}, b.Name())
		}
		return ok
	})
	return ok
}

// copyPlace copies a variable or a field that firstElem gave, because each node
// has one place in the tree.
func copyPlace(x ast.Expr) ast.Expr {
	switch x := ast.Unparen(x).(type) {
	case *ast.SelectorExpr:
		return &ast.SelectorExpr{X: copyPlace(x.X), Sel: &ast.Ident{NamePos: x.Sel.NamePos, Name: x.Sel.Name}}
	case *ast.Ident:
		return &ast.Ident{NamePos: x.NamePos, Name: x.Name}
	}
	return x
}

// asmMemory gives the results of the //lean:trusted functions with no body that
// can hold memory. Another result, or a variable of the program, can hold the same
// memory, and the model has each result as new memory.
func asmMemory(info *types.Info, files []*ast.File) (at []ast.Expr) {
	for _, file := range files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body != nil || fd.Type.Results == nil || !docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			for _, field := range fd.Type.Results.List {
				ty := info.TypeOf(field.Type)
				if b, ok := ty.Underlying().(*types.Basic); ok && b.Kind() != types.UnsafePointer || noPointer(ty) {
					continue
				}
				at = append(at, field.Type)
			}
		}
	}
	return at
}

// runsAsm tells if fn is a //lean:trusted function that names one with no body.
func (t *translator) runsAsm(fn *types.Func) (found bool) {
	if fn == nil {
		return false
	}
	fd := t.declOf(fn.Origin())
	if fd == nil || fd.Body == nil || !docHas(fd.Doc, "//lean:trusted") {
		return false
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if g, ok := t.info.Uses[id].(*types.Func); ok {
				d := t.declOf(g)
				found = found || d != nil && d.Body == nil
			}
		}
		return !found
	})
	return found
}

// checkAsmVars rejects each package-level variable that an assembly file of the
// package writes: the model takes a variable that no Go code changes as a
// constant. It does not follow an address, so it does not see a write through
// one (LEAQ ·v(SB), AX).
func (t *translator) checkAsmVars() {
	p := t.opts.goPackages[t.opts.sourcePkgPath]
	seen := map[*types.Var]bool{}
	for _, name := range slices.Concat(p.SFiles, p.HFiles) {
		src, err := os.ReadFile(filepath.Join(p.Dir, name))
		if err != nil {
			t.errorf(t.files[0].Pos(), "%v", err)
			continue
		}
		for _, w := range asmWrites(string(src)) {
			v, ok := t.pkg.Scope().Lookup(w.name).(*types.Var)
			if !ok || seen[v] {
				continue
			}
			seen[v] = true
			detail := fmt.Sprintf("the package-level variable %s, which assembly can write (%s:%d): the model does not have the write", w.name, name, w.line)
			if t.scope.skippable(v) {
				t.drop(v, t.fset.Position(v.Pos()), "unsupported: "+detail)
				continue
			}
			t.record(&Error{Pos: t.fset.Position(v.Pos()), Kind: Unsupported, Name: "a package-level variable that assembly can write",
				Msg: "unsupported: " + detail + "\n    Give the assembly a pointer to the value, or have it return the value."})
		}
	}
}

// asmWrite is a name that an instruction can write, and its line.
type asmWrite struct {
	name string
	line int
}

var (
	asmSkip   = regexp.MustCompile(`(?s)/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])+'`)
	asmDefine = regexp.MustCompile(`^\s*#\s*define\s+[\pL_][\pL\pN_]*(\([^)]*\))?`)
	asmLabel  = regexp.MustCompile(`^\s*[\pL_][\pL\pN_]*:`)
	asmStmt   = regexp.MustCompile(`^\s*([A-Z][A-Z0-9.]*)\s+(.*?)[\s\\]*$`)
	asmName   = regexp.MustCompile(`·([\pL_][\pL\pN_]*)(<)?`)
	asmPlace  = regexp.MustCompile(`^\$?[\pL\pN_∕·]+([+-][\pL\pN_]+)*\(SB\)$`)
)

// asmWrites gives the names in an assembly file, other than the static ones
// (name<>), that an instruction can write.
func asmWrites(src string) (out []asmWrite) {
	src = asmSkip.ReplaceAllStringFunc(src, func(s string) string {
		if s[0] == '/' {
			return " " + strings.Repeat("\n", strings.Count(s, "\n"))
		}
		return "0"
	})
	for i, line := range strings.Split(src, "\n") {
		for _, stmt := range strings.Split(asmDefine.ReplaceAllString(line, ""), ";") {
			stmt = asmLabel.ReplaceAllString(stmt, "")
			op, operands := "", []string{stmt}
			if m := asmStmt.FindStringSubmatch(stmt); m != nil {
				op, operands = m[1], asmOperands(m[2])
			}
			for j, o := range operands {
				if op != "" && asmReads(op, o, j == len(operands)-1) {
					continue
				}
				for _, m := range asmName.FindAllStringSubmatch(o, -1) {
					if m[2] == "" {
						out = append(out, asmWrite{m[1], i + 1})
					}
				}
			}
		}
	}
	return out
}

// asmReads tells if the instruction op only reads its operand, or takes its
// address. The assembler of Go has the place that an instruction writes last. A
// form that the function does not know, such as the argument of a macro, is a
// write.
func asmReads(op, operand string, last bool) bool {
	switch {
	case !asmPlace.MatchString(operand):
		return false
	case operand[0] == '$':
		return true
	case op == "DATA" || op == "GLOBL" || strings.HasPrefix(op, "XCHG") || strings.HasPrefix(op, "CMPXCHG"):
		return false
	}
	return !last || strings.HasPrefix(op, "CMP") || strings.HasPrefix(op, "TEST")
}

// asmOperands splits the operands of an instruction.
func asmOperands(s string) (out []string) {
	depth, start := 0, 0
	for i, c := range s {
		switch c {
		case '(', '[':
			depth++
		case ')', ']':
			depth--
		case ',':
			if depth == 0 {
				out, start = append(out, strings.TrimSpace(s[start:i])), i+1
			}
		}
	}
	return append(out, strings.TrimSpace(s[start:]))
}
