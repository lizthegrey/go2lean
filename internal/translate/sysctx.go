package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"path/filepath"
	"slices"
	"strconv"
)

// Contexts in a concurrent program (issue #358, step 1 of #1125).
//
// A context.Context, a context.CancelFunc and an error are integers of the
// model, and 0 is nil for each of them (see Conc.Ctx):
//   - a context is -1 for context.Background(), -2 for context.TODO(), and
//     h + 1 for the context of context.WithCancel with the Done channel h;
//   - a CancelFunc has the number of its context;
//   - a context error is 1 for context.Canceled and 2 for context.DeadlineExceeded.
//
// So == is exact: Go compares two contexts of WithCancel by their pointers,
// and these errors are one value each. ctxTypes rejects conversions from
// other types into these interfaces.

// sysContext says that the type is context.Context.
func sysContext(ty types.Type) bool {
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "context" && n.Obj().Name() == "Context"
}

// sysError says that the type is error.
func sysError(ty types.Type) bool {
	return types.Identical(ty, types.Universe.Lookup("error").Type())
}

// sysCancel says that the type is context.CancelFunc or func(): the only
// function values of the model are those of context.WithCancel, and nil.
func sysCancel(ty types.Type) bool {
	ty = types.Unalias(ty)
	if n, ok := ty.(*types.Named); ok {
		return n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "context" && n.Obj().Name() == "CancelFunc"
	}
	sig, ok := ty.(*types.Signature)
	return ok && sig.Recv() == nil && sig.Params().Len() == 0 && sig.Results().Len() == 0 && sig.TypeParams().Len() == 0
}

// contextErrs gives the number of an error variable of the package context.
var contextErrs = map[string]int{"Canceled": 1, "DeadlineExceeded": 2}

// contextErr gives the name of the error variable of the package context that
// the expression is, or "". After a dot import it is a name alone.
func (t *translator) contextErr(e ast.Expr) string {
	var id *ast.Ident
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		id = e
	case *ast.SelectorExpr:
		id = e.Sel
	default:
		return ""
	}
	v, ok := t.info.Uses[id].(*types.Var)
	if !ok || v.IsField() || v.Pkg() == nil || v.Pkg().Path() != "context" || contextErrs[v.Name()] == 0 {
		return ""
	}
	return v.Name()
}

// ctxTypes rejects what would put another value in a variable of the type
// error or context.Context: Go converts a value of another type with these
// methods, with no text for it in the program. The model would keep the value
// and lose its type. It also rejects an assignment to context.Canceled.
//
// A conversion can be to a part of a value, as in result{e1{1}}, where no
// expression has the type error. So the check looks at the types of all
// expressions and at each part of them. A pointer and a function need no part:
// the program has an expression for what they point to, and for a call.
func (t *translator) ctxTypes(order []*ast.FuncDecl) {
	t.sysDone = false
	// The interfaces error and context.Context, if a type of the program has
	// them. The package need not import context to have a context.
	var ifaces []*types.Interface
	parts := map[types.Type]bool{}
	var part func(ty types.Type)
	part = func(ty types.Type) {
		if ty == nil || parts[ty] {
			return
		}
		parts[ty] = true
		if sysError(ty) || sysContext(ty) || sysFileInfo(ty) {
			ifaces = append(ifaces, ty.Underlying().(*types.Interface))
			return
		}
		switch u := ty.Underlying().(type) {
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				part(u.Field(i).Type())
			}
		case *types.Array:
			part(u.Elem())
		case *types.Slice:
			part(u.Elem())
		case *types.Chan:
			part(u.Elem())
		case *types.Map:
			part(u.Elem())
		}
	}
	type value struct {
		at ast.Expr
		ty types.Type
	}
	var values []value
	seen := map[types.Type]bool{}
	var check func(e ast.Expr, ty types.Type)
	check = func(e ast.Expr, ty types.Type) {
		if ty == nil {
			return
		}
		if u, ok := types.Unalias(ty).(*types.Tuple); ok {
			for i := 0; i < u.Len(); i++ {
				check(e, u.At(i).Type())
			}
			return
		}
		part(ty)
		if !types.IsInterface(ty) && !seen[ty] {
			seen[ty] = true
			values = append(values, value{e, ty})
		}
	}
	for _, fd := range order {
		if t.sysLitOf[fd] != nil || fd.Body == nil {
			continue // a literal is in the body of its function
		}
		ast.Inspect(fd, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.RangeStmt:
				// The elements have no expression.
				switch u := t.info.TypeOf(n.X).Underlying().(type) {
				case *types.Slice:
					check(n.X, u.Elem())
				case *types.Array:
					check(n.X, u.Elem())
				case *types.Chan:
					check(n.X, u.Elem())
				}
			case ast.Expr:
				if sel, ok := n.(*ast.SelectorExpr); ok {
					if fn, ok := t.info.Uses[sel.Sel].(*types.Func); ok && fn.FullName() == "(context.Context).Done" {
						t.sysDone = true
					}
				}
				if tv, ok := t.info.Types[n]; ok && tv.IsType() {
					return true // the name of a type is no value of it
				} else if ok {
					check(n, tv.Type)
				} else if id, ok := n.(*ast.Ident); ok {
					if v, ok := t.info.ObjectOf(id).(*types.Var); ok {
						check(id, v.Type())
					}
				}
			}
			return true
		})
	}
	if len(ifaces) == 0 {
		return
	}
	for _, v := range values {
		if slices.ContainsFunc(ifaces, func(i *types.Interface) bool { return types.Implements(v.ty, i) }) {
			t.unsupported(v.at, "a value of the type "+types.TypeString(v.ty, t.qualifier)+", which can be an error, a context or an fs.FileInfo, in a concurrent program that has values of the type error, context.Context or fs.FileInfo (the errors of the model are nil, context.Canceled and context.DeadlineExceeded)")
		}
	}
	t.contextErrChanges(order[0])
}

// sameDone says that x == y can compare the Done channels of two contexts.
// Each context of the model has its own channel. In Go the contexts that are
// cancelled before a call of Done have one channel, the closedchan of the
// package context. A Done channel has the type <-chan struct{} in each variable
// that holds it, or another type with this underlying type: Go does not convert
// it to a channel that can send.
func (sf *sysFunc) sameDone(x, y types.TypeAndValue) bool {
	return sf.t.sysDone && !x.IsNil() && !y.IsNil() && hasDone(x.Type) && hasDone(y.Type)
}

// hasDone says that a comparison of two values of the type compares channels
// that can be Done channels.
func hasDone(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Chan:
		return u.Dir() == types.RecvOnly && types.Identical(u.Elem(), types.NewStruct(nil, nil))
	case *types.Array:
		return hasDone(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if hasDone(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

const sameDoneMsg = "a comparison of two channels of the type <-chan struct{}, with a call of ctx.Done() (in Go two cancelled contexts can have the same channel)"

// contextErrWrite is a place that writes context.Canceled or
// context.DeadlineExceeded, or takes its address.
type contextErrWrite struct {
	at   ast.Expr
	name string
}

// contextErrWrites gives these places in a file. name gives the name of the
// variable that an expression is, or "".
func contextErrWrites(f *ast.File, name func(ast.Expr) string) []contextErrWrite {
	var out []contextErrWrite
	ast.Inspect(f, func(n ast.Node) bool {
		var written []ast.Expr
		switch n := n.(type) {
		case *ast.AssignStmt:
			if n.Tok != token.DEFINE {
				written = n.Lhs
			}
		case *ast.RangeStmt:
			if n.Tok == token.ASSIGN {
				written = []ast.Expr{n.Key, n.Value}
			}
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				written = []ast.Expr{n.X}
			}
		}
		for _, e := range written {
			if e == nil {
				continue
			}
			if v := name(e); v != "" {
				out = append(out, contextErrWrite{e, v})
			}
		}
		return true
	})
	return out
}

// ownContextErrWrites gives the places in the package.
func (t *translator) ownContextErrWrites() []contextErrWrite {
	var out []contextErrWrite
	for _, f := range t.files {
		out = append(out, contextErrWrites(f, t.contextErr)...)
	}
	return out
}

// contextErrChanges rejects an assignment to context.Canceled or
// context.DeadlineExceeded, and its address, in the whole program: in the
// package, in each package that it imports, also of another module, in each
// file of the module, since a package that imports this one is a part of the
// program too, and in each package that these files import (issue #1365). The
// last two checks are on the syntax, as externalWrites. at is a function of the
// concurrent program.
func (t *translator) contextErrChanges(at ast.Node) {
	if t.contextErrsChecked {
		return
	}
	t.contextErrsChecked = true
	own := t.ownContextErrWrites()
	for _, w := range own {
		t.unsupported(w.at, "a change of context."+w.name+" in a package with a concurrent program that uses errors")
	}
	if len(own) > 0 {
		return
	}
	reject := func(where string) {
		t.unsupported(at, "a concurrent program that uses errors, and "+where)
	}
	for _, p := range t.importsOf(t.pkg) {
		if why := t.depFactsOf(p).contextErrs; why != "" {
			reject(why)
			return
		}
	}
	if where := t.systemErrModuleWrite("context", contextErrs); where != "" {
		reject(where)
	}
}

// systemErrModuleWrite finds syntax that changes a standard-library variable in
// a file of the module, including importers outside the translated package, or
// in a package that these files import, also of another module.
func (t *translator) systemErrModuleWrite(path string, names map[string]int) string {
	root := ""
	if t.opts.Dir != "" {
		root = moduleRoot(t.opts.Dir)
	}
	if root == "" {
		return ""
	}
	for name := range names {
		if !watchedVars()[name] {
			panic("go2lean does not look for " + path + "." + name + " in the other packages (watchedVars)")
		}
	}
	files, fset := t.moduleFiles(root)
	outside := t.outsideFiles(root)
	for i, f := range slices.Concat(files, outside.files) {
		for _, imp := range f.Imports {
			if imported, _ := strconv.Unquote(imp.Path.Value); imported != path {
				continue
			}
			as := filepath.Base(path)
			if imp.Name != nil {
				as = imp.Name.Name
			}
			ws := contextErrWrites(f, func(e ast.Expr) string {
				if path == "os" {
					if ptr, ok := ast.Unparen(e).(*ast.StarExpr); ok {
						e = ptr.X
					}
				}
				id, _ := ast.Unparen(e).(*ast.Ident)
				if sel, ok := ast.Unparen(e).(*ast.SelectorExpr); ok {
					if x, ok := sel.X.(*ast.Ident); ok && x.Name == as {
						id = sel.Sel
					}
				} else if as != "." {
					return ""
				}
				if id == nil || names[id.Name] == 0 {
					return ""
				}
				return id.Name
			})
			if len(ws) == 0 {
				continue
			}
			if i >= len(files) {
				return "the package " + outside.pkgs[i-len(files)] + ", which a file of the module imports, directly or not, and which changes " + path + "." + ws[0].name
			}
			pos := fset.Position(ws[0].at.Pos())
			if rel, err := filepath.Rel(root, pos.Filename); err == nil {
				pos.Filename = rel
			}
			return "a file of the module that changes " + path + "." + ws[0].name + " (" + pos.String() + ")"
		}
	}
	return outside.unread
}

// contextFunc gives the name of the function of the package context that a
// call calls, or "".
func (sf *sysFunc) contextFunc(e ast.Expr) string {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return ""
	}
	fn := sf.t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "context" || fn.Type().(*types.Signature).Recv() != nil {
		return ""
	}
	return fn.Name()
}

// contextMethod gives the context and the name of the method that a call of a
// method of a context.Context calls, or "".
func (sf *sysFunc) contextMethod(c *ast.CallExpr) (ast.Expr, string) {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil, ""
	}
	if s := sf.t.info.Selections[sel]; s == nil || s.Kind() != types.MethodVal || !sysContext(sf.t.info.TypeOf(sel.X)) {
		return nil, ""
	}
	return sel.X, sel.Sel.Name
}

// withCancel translates ctx, cancel := context.WithCancel(parent).
func (sf *sysFunc) withCancel(lhs []ast.Expr, c *ast.CallExpr, at ast.Node) {
	// The operands of the targets come before the parent.
	d, flush := sf.dsts(lhs, at)
	parent := sf.exprOf(c.Args[0], sf.t.callee(c).Type().(*types.Signature).Params().At(0).Type())
	// The context and its CancelFunc have one number.
	sf.emit(at, fmt.Sprintf(".makeCtx %d %s", d[0], parent))
	sf.emit(at, fmt.Sprintf(".assign %d (.var %d)", d[1], d[0]))
	flush()
}

// cancelValue says that the expression, the function of a call, is a variable
// or a part of one that holds a CancelFunc.
func (sf *sysFunc) cancelValue(e ast.Expr) bool {
	t := sf.t
	if !sysCancel(t.info.TypeOf(e)) {
		return false
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		_, ok := t.info.Uses[e].(*types.Var)
		return ok
	case *ast.SelectorExpr:
		_, ok := t.info.Uses[e.Sel].(*types.Var)
		return ok
	case *ast.IndexExpr:
		_, generic := t.info.TypeOf(e.X).Underlying().(*types.Signature)
		return !generic
	}
	return false
}

// contextCall translates a call of a context that gives a value: Background,
// TODO, ctx.Done(), ctx.Err() and errors.Is.
func (sf *sysFunc) contextCall(c *ast.CallExpr) (string, bool) {
	switch sf.contextFunc(c) {
	case "Background":
		return "(.lit (-1))", true
	case "TODO":
		return "(.lit (-2))", true
	}
	if fn := sf.t.callee(c); fn != nil && fn.FullName() == "errors.Is" && len(c.Args) == 2 {
		// The errors of the model have no Unwrap and no Is method.
		ty := types.Universe.Lookup("error").Type()
		// A built error can wrap one (%w): textEq has each of the two answers.
		x := sf.exprOf(c.Args[0], ty)
		return sf.textEq(x, sf.exprOf(c.Args[1], ty), sf.t.info.Types[c.Args[1]].IsNil(), c), true
	}
	x, name := sf.contextMethod(c)
	switch name {
	case "Done":
		ctx := sf.expr(x)
		// A method of a nil interface panics.
		sf.check(c, "(.not (.eq "+ctx+" (.lit 0)))")
		// h + 1 gives h, and the others a nil channel, -1.
		return fmt.Sprintf("(.sub (.mul (.lt (.lit 0) %s) %s) (.lit 1))", ctx, ctx), true
	case "Err":
		ctx, dst := sf.expr(x), sf.tmp()
		sf.emit(c, fmt.Sprintf(".ctxErr %d %s", dst, ctx))
		return fmt.Sprintf("(.var %d)", dst), true
	}
	return "", false
}
