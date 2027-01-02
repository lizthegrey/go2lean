package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
)

// An assertion of an error to an interface that an error type of the package
// implements (issue #1630):
//
//	c, ok := err.(causer)
//	if ok { err = c.Cause() }
//
// An interface of the package is a sum of struct values in the model (iface.go),
// which has no case for an error. So the code is written with two functions, before
// the translation, and c is the error itself, or nil if ok is false:
//
//	c, ok := errAs_causer(err)
//	if ok { err = errAs_causer_Cause(c) }
//
// The bodies that the analyses read are Go, with one assertion for each error type of
// the package that implements the interface. The model of them is in
// errAssertDecl. It is not the body: errAs_causer also has the error types that the
// package does not know (Err.dynImplements), and errAs_causer_Cause stops with
// GoError.pastLen for each type that has no case. Go calls a method there of which
// go2lean knows nothing. No contract permits the stop and nothing recovers it, so a
// proof shows that there is no such error.

// errAsserts is what lowerErrAsserts wrote.
type errAsserts struct {
	funcs map[*ast.Ident]*errAssert // by the name of the function
}

// errAssert is a function that lowerErrAsserts wrote.
type errAssert struct {
	at     ast.Node   // the assertion or the call in the source
	iface  ast.Expr   // the interface, for errAs_I
	method string     // the method, for errAs_I_M
	impls  []ast.Expr // the error types with a case: T or *T
	name   string     // the name of the interface in the source
}

// of gives what fd is, or nil.
func (l *errAsserts) of(fd *ast.FuncDecl) *errAssert {
	if l == nil {
		return nil
	}
	return l.funcs[fd.Name]
}

// stops tells if n is a function whose model can stop with GoError.pastLen.
func (l *errAsserts) stops(n ast.Node) bool {
	fd, ok := n.(*ast.FuncDecl)
	a := (*errAssert)(nil)
	if ok {
		a = l.of(fd)
	}
	return a != nil && a.method != ""
}

// lowerErrAsserts writes the assertions of the files that have the form above, and
// gives the function that undoes that. The caller type-checks the new code.
// Another assertion stays, and is an error later.
func lowerErrAsserts(pkg *types.Package, info *types.Info, files []*ast.File) (*errAsserts, func()) {
	l := &errAsserts{funcs: map[*ast.Ident]*errAssert{}}
	used := map[string]bool{}
	top := map[types.Object]topType{}
	for _, file := range files {
		ast.Inspect(file, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				used[id.Name] = true
			}
			return true
		})
		for _, d := range file.Decls {
			if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.TYPE {
				for _, sp := range g.Specs {
					ts := sp.(*ast.TypeSpec)
					top[info.Defs[ts.Name]] = topType{ts, file}
				}
			}
		}
	}
	for _, n := range []string{"error", "bool", "nil", "true", "false", "panic"} {
		if pkg.Scope().Lookup(n) != nil {
			return nil, nil // the functions use these names
		}
	}
	var undo []func()
	byKey := map[string]*ast.Ident{}
	for _, file := range files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil || docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			for _, a := range errAssertsIn(pkg, info, fd, top) {
				impls := errImpls(pkg, a.iface)
				if len(impls) == 0 {
					continue
				}
				tn := a.tn
				var typ ast.Expr = &ast.Ident{Name: tn.Name(), NamePos: a.expr.Pos()}
				if a.local != nil {
					typ = a.local.Type
				}
				// The types of the parameters are right in the file of the interface.
				to := file
				if a.file != nil {
					to = a.file
				}
				// A name of its own: the interface can be local to the function, and
				// another function can have one with the same name.
				fn := func(key, name string, make func(id *ast.Ident) *ast.FuncDecl, as *errAssert) *ast.Ident {
					if id := byKey[key]; id != nil {
						return id // the same interface
					}
					free := name
					for i := 2; used[free]; i++ {
						free = name + strconv.Itoa(i)
					}
					used[free] = true
					id := &ast.Ident{Name: free, NamePos: as.at.Pos()}
					byKey[key] = id
					l.funcs[id] = as
					old := to.Decls
					to.Decls = append(old[:len(old):len(old)], make(id))
					undo = append(undo, func() { to.Decls = old })
					return id
				}
				at := a.expr.Pos()
				key := fmt.Sprintf("%p", tn)
				var exprs []ast.Expr
				for _, im := range impls {
					exprs = append(exprs, im.expr(at))
				}
				name := "errAs_" + tn.Name()
				id := fn(key, name, func(id *ast.Ident) *ast.FuncDecl { return errAssertFunc(id, typ, at) },
					&errAssert{at: a.expr, iface: typ, name: tn.Name(), impls: exprs})
				rhs := a.stmt.Rhs[0]
				a.stmt.Rhs[0] = &ast.CallExpr{Fun: &ast.Ident{Name: id.Name, NamePos: at}, Lparen: at, Args: []ast.Expr{a.expr.X}, Rparen: a.expr.Rparen}
				undo = append(undo, func() { a.stmt.Rhs[0] = rhs })
				for _, c := range a.calls {
					sel := ast.Unparen(c.Fun).(*ast.SelectorExpr)
					m := info.Uses[sel.Sel].(*types.Func)
					at := c.Pos()
					var exprs []ast.Expr
					for _, im := range impls {
						exprs = append(exprs, im.expr(at))
					}
					id := fn(key+"."+m.Name(), name+"_"+m.Name(), func(id *ast.Ident) *ast.FuncDecl {
						return errCallFunc(id, m.Name(), a.methods[m.Name()], exprs, at)
					}, &errAssert{at: c, method: m.Name(), name: tn.Name(), impls: exprs})
					fun, args := c.Fun, c.Args
					c.Fun = &ast.Ident{Name: id.Name, NamePos: at}
					c.Args = append([]ast.Expr{sel.X}, args...)
					undo = append(undo, func() { c.Fun, c.Args = fun, args })
				}
				if a.local != nil && a.last {
					undo = append(undo, dropLocalType(fd.Body, a.local))
				}
			}
		}
	}
	if len(undo) == 0 {
		return nil, nil
	}
	return l, func() {
		slices.Reverse(undo)
		for _, u := range undo {
			u()
		}
	}
}

// foundAssert is an assertion that lowerErrAsserts can write.
type foundAssert struct {
	stmt    *ast.AssignStmt
	expr    *ast.TypeAssertExpr
	tn      *types.TypeName
	iface   *types.Interface
	methods map[string]*ast.FuncType // the methods of the interface, in the source
	calls   []*ast.CallExpr          // the calls of the methods of the value
	local   *ast.TypeSpec            // the declaration, if it is in the function
	file    *ast.File                // the file of the declaration, if it is not
	last    bool                     // nothing uses local after this one is written
}

// errAssertsIn gives the statements c, ok := x.(I) of fd that lowerErrAsserts can
// write: x is an error, I is an interface of the package or of the function whose
// methods are all in its declaration, and each use of c is a call of a method or
// a comparison with nil. Not one in a function literal, a go or a defer statement:
// the model of a function value can lose GoError.pastLen.
func errAssertsIn(pkg *types.Package, info *types.Info, fd *ast.FuncDecl, top map[types.Object]topType) (out []*foundAssert) {
	specs := map[types.Object]*ast.TypeSpec{}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if s, ok := n.(*ast.TypeSpec); ok {
			specs[info.Defs[s.Name]] = s
		}
		return true
	})
	uses := map[types.Object]int{}
	ast.Inspect(fd, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && info.Uses[id] != nil {
			uses[info.Uses[id]]++
		}
		return true
	})
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n.(type) {
		case *ast.FuncLit, *ast.GoStmt, *ast.DeferStmt:
			return false
		}
		s, ok := n.(*ast.AssignStmt)
		if !ok || s.Tok != token.DEFINE || len(s.Lhs) != 2 || len(s.Rhs) != 1 {
			return true
		}
		e, ok := ast.Unparen(s.Rhs[0]).(*ast.TypeAssertExpr)
		if !ok || e.Type == nil || !isError(info.TypeOf(e.X)) {
			return true
		}
		id, ok := ast.Unparen(e.Type).(*ast.Ident)
		if !ok {
			return true
		}
		tn, ok := info.Uses[id].(*types.TypeName)
		if !ok || tn.IsAlias() || tn.Pkg() != pkg {
			return true
		}
		named, ok := tn.Type().(*types.Named)
		if !ok || named.TypeParams().Len() > 0 {
			return true
		}
		iface, ok := named.Underlying().(*types.Interface)
		if !ok || iface.NumMethods() == 0 {
			return true
		}
		a := &foundAssert{stmt: s, expr: e, tn: tn, iface: iface}
		spec := specs[tn]
		if tn.Parent() != pkg.Scope() {
			if a.local = spec; spec == nil || !outerNames(pkg, info, spec.Type) {
				return true
			}
		} else {
			spec, a.file = top[tn].spec, top[tn].file
		}
		if a.methods = ownMethods(spec); a.methods == nil {
			return true
		}
		c, _ := s.Lhs[0].(*ast.Ident)
		if c == nil {
			return true
		}
		if c.Name != "_" {
			v := info.Defs[c]
			if v == nil {
				return true // c is an old variable
			}
			calls, ok := onlyCalls(info, fd.Body, v)
			if !ok {
				return true
			}
			a.calls = calls
		}
		out = append(out, a)
		return true
	})
	left := map[types.Object]int{}
	for _, a := range out {
		left[a.tn]++
	}
	for _, a := range out {
		left[a.tn]--
		n := 0
		for _, b := range out {
			if b.tn == a.tn {
				n++
			}
		}
		a.last = left[a.tn] == 0 && uses[a.tn] == n
	}
	return out
}

// topType is a type declaration of the package, and its file.
type topType struct {
	spec *ast.TypeSpec
	file *ast.File
}

// ownMethods gives the methods in the declaration of an interface, or nil if it
// embeds another one.
func ownMethods(ts *ast.TypeSpec) map[string]*ast.FuncType {
	if ts == nil || ts.Assign.IsValid() {
		return nil
	}
	it, ok := ast.Unparen(ts.Type).(*ast.InterfaceType)
	if !ok {
		return nil
	}
	out := map[string]*ast.FuncType{}
	for _, f := range it.Methods.List {
		ft, ok := f.Type.(*ast.FuncType)
		if !ok || len(f.Names) != 1 {
			return nil
		}
		out[f.Names[0].Name] = ft
	}
	return out
}

// outerNames tells if e, a type in a function, uses only names that mean the same
// outside of the function.
func outerNames(pkg *types.Package, info *types.Info, e ast.Expr) bool {
	ok := true
	ast.Inspect(e, func(n ast.Node) bool {
		if id, isID := n.(*ast.Ident); isID {
			if o := info.Uses[id]; o != nil && o.Pkg() == pkg && o.Parent() != pkg.Scope() {
				_, isPkg := o.(*types.PkgName)
				ok = ok && isPkg
			}
		}
		return ok
	})
	return ok
}

// onlyCalls gives the calls v.M(…) in the body, and false if it has another use
// of v than that and a comparison with nil.
func onlyCalls(info *types.Info, body ast.Node, v types.Object) (calls []*ast.CallExpr, ok bool) {
	fine := map[ast.Expr]bool{}
	ok = true
	is := func(e ast.Expr) bool {
		id, isID := ast.Unparen(e).(*ast.Ident)
		return isID && info.Uses[id] == v
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit, *ast.GoStmt, *ast.DeferStmt:
			ast.Inspect(n, func(n ast.Node) bool {
				if id, isID := n.(*ast.Ident); isID && info.Uses[id] == v {
					ok = false
				}
				return ok
			})
			return false
		case *ast.CallExpr:
			if s, isSel := ast.Unparen(n.Fun).(*ast.SelectorExpr); isSel && is(s.X) {
				fine[ast.Unparen(s.X)] = true
				calls = append(calls, n)
			}
		case *ast.BinaryExpr:
			if (n.Op == token.EQL || n.Op == token.NEQ) && (info.Types[n.X].IsNil() || info.Types[n.Y].IsNil()) {
				fine[ast.Unparen(n.X)], fine[ast.Unparen(n.Y)] = true, true
			}
		case *ast.Ident:
			if info.Uses[n] == v && !fine[n] {
				ok = false
			}
		}
		return ok
	})
	return calls, ok
}

// errImpl is an error type of the package, or a pointer to one.
type errImpl struct {
	tn  *types.TypeName
	ptr bool
}

// expr is the type in the code, at a place.
func (e errImpl) expr(at token.Pos) ast.Expr {
	id := &ast.Ident{Name: e.tn.Name(), NamePos: at}
	if e.ptr {
		return &ast.StarExpr{Star: at, X: id}
	}
	return id
}

// errImpls gives the error types of the package that implement the interface, of
// those that the model has a form for: a struct, a pointer to one and a named
// string. The model stops for another one.
func errImpls(pkg *types.Package, iface *types.Interface) (out []errImpl) {
	for _, n := range pkg.Scope().Names() {
		tn, ok := pkg.Scope().Lookup(n).(*types.TypeName)
		if !ok || tn.IsAlias() || types.IsInterface(tn.Type()) {
			continue
		}
		if named, ok := tn.Type().(*types.Named); !ok || named.TypeParams().Len() > 0 {
			continue
		}
		_, isStruct := tn.Type().Underlying().(*types.Struct)
		for _, ptr := range []bool{false, true} {
			if !isStruct && (ptr || !isString(tn.Type())) {
				continue
			}
			ty := tn.Type()
			if ptr {
				ty = types.NewPointer(ty)
			}
			if types.Implements(ty, errorIface()) && types.Implements(ty, iface) {
				out = append(out, errImpl{tn, ptr})
			}
		}
	}
	return out
}

// dropLocalType removes the declaration ts from the body.
func dropLocalType(body *ast.BlockStmt, ts *ast.TypeSpec) func() {
	undo := func() {}
	ast.Inspect(body, func(n ast.Node) bool {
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
		for i, s := range *list {
			d, ok := s.(*ast.DeclStmt)
			if !ok {
				continue
			}
			g := d.Decl.(*ast.GenDecl)
			j := slices.Index(g.Specs, ast.Spec(ts))
			if j < 0 {
				continue
			}
			if len(g.Specs) > 1 {
				old := g.Specs
				g.Specs = slices.Delete(slices.Clone(old), j, j+1)
				undo = func() { g.Specs = old }
			} else {
				old := *list
				*list = slices.Delete(slices.Clone(old), i, i+1)
				undo = func() { *list = old }
			}
			return false
		}
		return true
	})
	return undo
}

// errAssertFunc writes errAs_I:
//
//	func errAs_I(err error) (error, bool) {
//		if _, ok := err.(I); ok { return err, true }
//		return nil, false
//	}
func errAssertFunc(id *ast.Ident, iface ast.Expr, at token.Pos) *ast.FuncDecl {
	name := func(n string) *ast.Ident { return &ast.Ident{Name: n, NamePos: at} }
	late := func(n string) *ast.Ident { return &ast.Ident{Name: n, NamePos: at + 2} }
	return &ast.FuncDecl{
		Name: id,
		Type: &ast.FuncType{Func: at,
			Params:  &ast.FieldList{Opening: at, Closing: at, List: []*ast.Field{{Names: []*ast.Ident{name("err")}, Type: name("error")}}},
			Results: &ast.FieldList{Opening: at, Closing: at, List: []*ast.Field{{Type: name("error")}, {Type: name("bool")}}}},
		Body: &ast.BlockStmt{Lbrace: at, Rbrace: at + 2, List: []ast.Stmt{
			&ast.IfStmt{If: at,
				Init: &ast.AssignStmt{Lhs: []ast.Expr{name("_"), name("ok")}, TokPos: at, Tok: token.DEFINE,
					Rhs: []ast.Expr{&ast.TypeAssertExpr{X: name("err"), Lparen: at, Type: iface, Rparen: at}}},
				Cond: late("ok"),
				Body: &ast.BlockStmt{Lbrace: at + 2, Rbrace: at + 2, List: []ast.Stmt{
					&ast.ReturnStmt{Return: at + 2, Results: []ast.Expr{late("err"), late("true")}}}},
			},
			&ast.ReturnStmt{Return: at + 2, Results: []ast.Expr{late("nil"), late("false")}},
		}},
	}
}

// errCallFunc writes errAs_I_M, for a method M(p0 P) R and the types impls:
//
//	func errAs_I_M(err error, p0 P) R {
//		if x, ok := err.(*T); ok { return x.M(p0) }
//		panic("")
//	}
func errCallFunc(id *ast.Ident, method string, sig *ast.FuncType, impls []ast.Expr, at token.Pos) *ast.FuncDecl {
	name := func(n string) *ast.Ident { return &ast.Ident{Name: n, NamePos: at} }
	late := func(n string) *ast.Ident { return &ast.Ident{Name: n, NamePos: at + 2} }
	typ := &ast.FuncType{Func: at, Params: &ast.FieldList{Opening: at, Closing: at, List: []*ast.Field{{Names: []*ast.Ident{name("err")}, Type: name("error")}}}}
	var args []string
	variadic := false
	for _, f := range sig.Params.List {
		for range max(1, len(f.Names)) {
			p := "p" + strconv.Itoa(len(args))
			args = append(args, p)
			typ.Params.List = append(typ.Params.List, &ast.Field{Names: []*ast.Ident{name(p)}, Type: f.Type})
		}
		if _, ok := f.Type.(*ast.Ellipsis); ok {
			variadic = true
		}
	}
	if sig.Results != nil {
		typ.Results = &ast.FieldList{Opening: at, Closing: at}
		for _, f := range sig.Results.List {
			for range max(1, len(f.Names)) {
				typ.Results.List = append(typ.Results.List, &ast.Field{Type: f.Type})
			}
		}
	}
	var body []ast.Stmt
	for _, ty := range impls {
		call := &ast.CallExpr{Fun: &ast.SelectorExpr{X: late("x"), Sel: late(method)}, Lparen: at + 2, Rparen: at + 2}
		for _, a := range args {
			call.Args = append(call.Args, late(a))
		}
		if variadic {
			call.Ellipsis = at + 2
		}
		do := []ast.Stmt{&ast.ReturnStmt{Return: at + 2, Results: []ast.Expr{call}}}
		if typ.Results.NumFields() == 0 {
			do = []ast.Stmt{&ast.ExprStmt{X: call}, &ast.ReturnStmt{Return: at + 2}}
		}
		body = append(body, &ast.IfStmt{If: at,
			Init: &ast.AssignStmt{Lhs: []ast.Expr{name("x"), name("ok")}, TokPos: at, Tok: token.DEFINE,
				Rhs: []ast.Expr{&ast.TypeAssertExpr{X: name("err"), Lparen: at, Type: ty, Rparen: at}}},
			Cond: late("ok"),
			Body: &ast.BlockStmt{Lbrace: at + 2, Rbrace: at + 2, List: do},
		})
	}
	body = append(body, &ast.ExprStmt{X: &ast.CallExpr{Fun: late("panic"), Lparen: at + 2, Rparen: at + 2,
		Args: []ast.Expr{&ast.BasicLit{ValuePos: at + 2, Kind: token.STRING, Value: `""`}}}})
	return &ast.FuncDecl{Name: id, Type: typ, Body: &ast.BlockStmt{Lbrace: at, Rbrace: at + 2, List: body}}
}

// errAssertDecl gives the model of fd, a function that lowerErrAsserts wrote.
func (t *translator) errAssertDecl(a *errAssert, fd *ast.FuncDecl) string {
	fn := t.funcObj(fd)
	sig := fn.Signature()
	name := t.funcLeanName(fn)
	var b strings.Builder
	if a.method == "" {
		t.usesAny = true
		has, ok := t.errHas(t.typeOf(a.iface).Underlying().(*types.Interface))
		if !ok {
			t.unsupported(a.at, "an assertion of an error to "+a.name+": an error of the standard library can implement it, and the model does not know the dynamic type of each one")
			return ""
		}
		fmt.Fprintf(&b, "\n/-- `_, _ = err.(%s)`: the error itself, if its type implements the interface. -/\n", a.name)
		fmt.Fprintf(&b, "@[spec] def %s (err : Option Go2Lean.Err) : GoM (Option Go2Lean.Err × Bool) :=\n", name)
		fmt.Fprintf(&b, "  pure (Err.assertIface %s err)\n", has)
		return b.String()
	}
	what := "a call of " + a.name + "." + a.method + " on an error"
	var binders, args strings.Builder
	for i := 1; i < sig.Params().Len(); i++ {
		p := sig.Params().At(i)
		fmt.Fprintf(&binders, " (a%d : %s)", i, t.leanType(p.Type(), a.at))
		fmt.Fprintf(&args, " a%d", i)
	}
	fmt.Fprintf(&b, "\n/-- The call of `%s.%s` on an error: the method of its type, if it is an error type of the package. The model stops for another type: nobody knows what its method does. -/\n", a.name, a.method)
	fmt.Fprintf(&b, "@[spec] def %s (err : Option Go2Lean.Err)%s : GoM %s :=\n  if err.isNone then throw (.panic \"invalid memory address or nil pointer dereference\") else\n", name, binders.String(), atom(t.leanType(sig.Results(), a.at)))
	for _, im := range a.impls {
		ty := t.typeOf(im)
		ref, ok := t.errRefOf(ty)
		obj, index, _ := types.LookupFieldOrMethod(ty, false, t.pkg, a.method)
		m, isFn := obj.(*types.Func)
		if !ok || ref.tn == nil || !isFn || len(index) > 1 {
			continue // the stop is right for it
		}
		if !t.checkErrType(ref.tn, a.at) {
			return ""
		}
		switch recv := "the method of " + types.TypeString(ty, t.qualifier); {
		case t.heapFuncs[m]:
			t.unsupported(a.at, what+": "+recv+" uses the heap")
			return ""
		case t.inputs[m]:
			t.unsupported(a.at, what+": "+recv+" reads an input (the clock, a file, a reader or the order of a map)")
			return ""
		case t.mayBlock(m):
			t.unsupported(a.at, what+": "+recv+" has "+mayBlockDirective)
			return ""
		case len(t.inout[m]) > 0:
			t.unsupported(a.at, what+": "+recv+" writes its receiver or a parameter")
			return ""
		}
		v := "v"
		if isPointerType(m.Signature().Recv().Type()) {
			v = "(some v)"
		}
		fmt.Fprintf(&b, "  match %s %v err with\n  | some v => %s %s%s\n  | none =>\n", ref.typedCall("Err.asTypeOf"), ref.ptr, t.funcLeanName(m), v, args.String())
	}
	b.WriteString("  throw .pastLen\n")
	// The checks of a function see the Go body, which calls the same methods.
	t.funcDecl(fd)
	return b.String()
}
