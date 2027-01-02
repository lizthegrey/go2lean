package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// The methods that errors.Is, errors.As and errors.Unwrap call (issue #872).
//
// They call the Is, As and Unwrap methods of the error and of the errors that it
// wraps. The model runs none of an error type that it does not have, and such an
// error can come from a parameter or a //lean:trusted function. So a call is an
// error if the program has an error type with such a method that can do more than
// give an answer: treeEffect says no to what it does not know.
//
// Trusted, as for Error (fmtpanic.go): the receiver is not a nil pointer.

// treeMethods are the methods that each function of package errors calls.
var treeMethods = map[string][]string{"Is": {"Is", "Unwrap"}, "As": {"As", "Unwrap"}, "Unwrap": {"Unwrap"}}

// isTreeMethod tells if fn has the name and the signature of one of these methods.
func isTreeMethod(fn *types.Func) bool {
	sig := fn.Type().(*types.Signature)
	if sig.Recv() == nil || sig.Results().Len() != 1 || sig.Variadic() {
		return false
	}
	ps, res := sig.Params(), sig.Results().At(0).Type()
	switch fn.Name() {
	case "Is":
		return ps.Len() == 1 && isError(ps.At(0).Type()) && isBool(res)
	case "As":
		return ps.Len() == 1 && isAny(ps.At(0).Type()) && isBool(res)
	case "Unwrap":
		s, ok := types.Unalias(res).(*types.Slice)
		return ps.Len() == 0 && (isError(res) || ok && isError(s.Elem()))
	}
	return false
}

// checkTreeCall rejects the call c of errors.Is, errors.As or errors.Unwrap (name) if
// a method that it calls can have an effect that the model does not have.
func (t *translator) checkTreeCall(c *ast.CallExpr, name string) {
	if why := t.treeCallEffect(name); why != "" {
		t.unsupportedFix(c, "a call of errors."+name+", with an error type whose Is, As or Unwrap method can have an effect",
			"a call of errors."+name+" can run the method "+why+". The model does not run it, so an effect of it (a write of a variable, a panic, another answer the next time) is lost (issue #872)",
			"Make the method only read its receiver and its argument: return e.err, t == ErrX, or o, ok := t.(*T)")
	}
}

// treeCallEffect gives the method that a call of errors.<name> can run and that is not
// known to have no effect, and why, or "".
func (t *translator) treeCallEffect(name string) (out string) {
	if why, ok := t.treeCalls[name]; ok {
		return why
	}
	defer func() {
		if t.treeCalls == nil {
			t.treeCalls = map[string]string{}
		}
		t.treeCalls[name] = out
	}()
	for _, m := range t.methodTypes() {
		if m.named != nil && m.named.Obj().Pkg() != t.pkg || !m.implements(errorIface()) {
			continue // of another package: depLocalTypes has it
		}
		effects := t.treeEffects(m.ty)
		for _, k := range treeMethods[name] {
			if why := effects[k]; why != "" {
				return k + " of " + types.TypeString(m.ty, t.qualifier) + ": " + why
			}
		}
	}
	for _, l := range t.depLocalTypes() {
		if l.unknown {
			return "Is, As or Unwrap of " + types.TypeString(l.ty, t.qualifier) + ": " + l.errWhy
		}
		if !l.methods["Error"] {
			continue
		}
		for _, k := range treeMethods[name] {
			if why := l.tree[k]; why != "" {
				return k + " of " + types.TypeString(l.ty, t.qualifier) + ": " + why
			}
		}
	}
	return ""
}

// treeEffects gives why each Is, As and Unwrap method of ty can have an effect, by name.
func (t *translator) treeEffects(ty types.Type) map[string]string {
	out := map[string]string{}
	ms := types.NewMethodSet(ty)
	for i := range ms.Len() {
		s := ms.At(i)
		fn, ok := s.Obj().(*types.Func)
		if !ok || !isTreeMethod(fn) {
			continue
		}
		why := ""
		switch p := fn.Pkg(); {
		case embedsNil(s):
			why = "it is the method of an embedded pointer or interface, which can be nil"
		case p == t.pkg:
			why = t.treeEffect(fn.Origin())
		case !isStdPath(p.Path()):
			// Of another package of the program, promoted through a struct.
			if why, ok = t.depModelOf(fn).tree[funcKey(fn)]; !ok {
				why = "package " + p.Path() + " does not say what it does"
			}
		}
		if why != "" {
			out[fn.Name()] = why
		}
	}
	return out
}

// treeFuncs is treeEffect for each method of the package, by funcKey, for the packages
// that import this one.
func (t *translator) treeFuncs() map[string]string {
	out := map[string]string{}
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if isTreeMethod(fn) {
			out[funcKey(fn)] = t.treeEffect(fn)
		}
	})
	return out
}

// treeEffect gives why the method fn, an Is, As or Unwrap of the package, can do more
// than read its receiver, its argument and what never changes, or "" if it cannot.
func (t *translator) treeEffect(fn *types.Func) string {
	fd := t.declOf(fn)
	if fd == nil || fd.Body == nil {
		return "its body is not known"
	}
	w := &treeWalk{t: t, fd: fd, sig: fn.Type().(*types.Signature), cast: map[types.Object]bool{}, ok: map[types.Object]types.Object{}, elem: map[types.Object]bool{}, busy: map[types.Object]bool{}}
	if why := w.block(fd.Body); why != "" || fn.Name() != "Unwrap" {
		return why
	}
	return w.ends()
}

// endless is why an Unwrap can make errors.Is run for ever.
const endless = "it can give back its receiver, a nil pointer or a new error with an Unwrap, so the chain of errors can have no end, and then the call never returns (issue #1531)"

// ends gives why the errors that the Unwrap method gives back can unwrap for ever, or ""
// (issue #1531): each one must be nil, a part of the receiver, or an error that wraps
// nothing. A part of the receiver can still be the receiver (e.err = e): see docs/trust.md.
func (w *treeWalk) ends() (why string) {
	res := w.sig.Results().At(0)
	ast.Inspect(w.fd.Body, func(n ast.Node) bool {
		r, ok := n.(*ast.ReturnStmt)
		if !ok || why != "" {
			return why == ""
		}
		if len(r.Results) == 0 {
			if !w.each(res, w.wrapsLess) {
				why = w.no(r, endless)
			}
		} else if !w.wrapsLess(r.Results[0]) {
			why = w.no(r, endless)
		}
		return true
	})
	return why
}

// wrapsLess tells if the error e, or each error in the slice e, is nil, a part of the
// receiver, or an error that wraps nothing.
func (w *treeWalk) wrapsLess(e ast.Expr) bool {
	t := w.t
	e = ast.Unparen(e)
	if isNil(t.info, e) {
		return true
	}
	ty := t.typeOf(e)
	if tup, ok := ty.(*types.Tuple); ok {
		ty = tup.At(0).Type() // x, ok := any(e).(error)
	}
	if !zeroIsNil(ty) {
		m, _, _ := types.LookupFieldOrMethod(ty, true, t.pkg, "Unwrap")
		if m == nil && !isTypeParam(ty) {
			return true
		}
		// A nil *T is an error that is not nil: its Unwrap can panic, or give it again. The
		// value of a field is smaller than the receiver.
		_, ptr := ty.Underlying().(*types.Pointer)
		return !ptr && !isTypeParam(ty) && w.part(e)
	}
	if id := w.ident(e); (id == nil || w.elem[t.info.Uses[id]]) && w.part(e) {
		return true // for another variable, see each value that it gets
	}
	switch x := e.(type) {
	case *ast.Ident, *ast.SelectorExpr:
		id := identOf(x.(ast.Expr))
		o := t.info.Uses[id]
		if w.local(o) {
			return w.each(o, w.wrapsLess)
		}
		// variable has seen that it is a sentinel, if its type is error.
		return isError(ty)
	case *ast.CompositeLit:
		return !slices.ContainsFunc(x.Elts, func(el ast.Expr) bool {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			return !w.wrapsLess(el)
		})
	case *ast.CallExpr:
		if t.info.Types[x.Fun].IsType() {
			return w.wrapsLess(x.Args[0])
		}
		return isPkgFunc(t.info, x, "errors", "New")
	}
	return false
}

// zeroIsNil tells if ty is an interface or a slice, whose zero value is no error.
func zeroIsNil(ty types.Type) bool {
	_, slice := ty.Underlying().(*types.Slice)
	return slice || types.IsInterface(ty) && !isTypeParam(ty)
}

// part tells if e is a field of the receiver, a part of one, or a local variable that only
// has such a value.
func (w *treeWalk) part(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.SelectorExpr:
		if s := w.t.info.Selections[x]; s == nil || s.Kind() != types.FieldVal {
			return false
		}
		to := ast.Unparen(x.X)
		if star, ok := to.(*ast.StarExpr); ok {
			to = star.X // (*e).err
		}
		if id := w.ident(to); id != nil {
			recv := w.fd.Recv.List[0].Names
			if len(recv) == 1 && w.t.info.Defs[recv[0]] == w.t.info.Uses[id] {
				return !w.t.assignsVar(w.fd.Body, w.t.info.Uses[id])
			}
		}
		return w.part(to)
	case *ast.IndexExpr:
		return w.part(x.X)
	case *ast.SliceExpr:
		return w.part(x.X)
	case *ast.TypeAssertExpr:
		return w.part(x.X)
	case *ast.Ident:
		o := w.t.info.Uses[x]
		return w.elem[o] || w.local(o) && w.each(o, w.part)
	}
	return false
}

// each tells if is holds for each value that the method gives the local variable o, which
// has one other than its zero value or is a named result. A zero value holds only if it is nil.
func (w *treeWalk) each(o types.Object, is func(ast.Expr) bool) bool {
	if w.busy[o] {
		return true // the assignment that is on the way answers for it
	}
	w.busy[o] = true
	defer delete(w.busy, o)
	n, all := 0, true
	set := func(l, r ast.Expr) {
		if id := w.ident(l); id != nil && w.t.info.ObjectOf(id) == o {
			n++
			all = all && r != nil && is(r)
		}
	}
	ast.Inspect(w.fd.Body, func(m ast.Node) bool {
		switch m := m.(type) {
		case *ast.AssignStmt:
			for i, l := range m.Lhs {
				switch {
				case len(m.Lhs) == len(m.Rhs):
					set(l, m.Rhs[i])
				case i == 0 && zeroIsNil(o.Type()):
					set(l, m.Rhs[0]) // x, ok := e.err.(T), which can give the zero value
				default:
					set(l, nil)
				}
			}
		case *ast.ValueSpec:
			for i, id := range m.Names {
				if len(m.Values) == len(m.Names) {
					set(id, m.Values[i])
				} else if len(m.Values) == 0 && w.t.info.Defs[id] == o {
					n++
					all = all && zeroIsNil(o.Type())
				}
			}
		case *ast.UnaryExpr:
			if m.Op == token.AND {
				set(m.X, nil)
			}
		}
		return true
	})
	return all && (n > 0 || w.sig.Results().At(0) == o)
}

// treeWalk reads the body of one method.
type treeWalk struct {
	t   *translator
	fd  *ast.FuncDecl
	sig *types.Signature
	// cast has the variables that hold the argument with another type:
	// o, ok := t.(*T), or a case of switch o := t.(type). The argument of Is is a
	// target that the model has, which is no type of the program behind a pointer,
	// and the target of As is a pointer that is not nil. So a read through one
	// that has a value does not panic. The value is false until the code has seen
	// that the assertion holds: ok has o for each ok.
	cast map[types.Object]bool
	ok   map[types.Object]types.Object
	elem map[types.Object]bool // the elements of a slice of the receiver
	busy map[types.Object]bool // see each
}

// ident gives the name that e is, or nil.
func (w *treeWalk) ident(e ast.Expr) *ast.Ident {
	id, _ := ast.Unparen(e).(*ast.Ident)
	return id
}

func (w *treeWalk) no(n ast.Node, why string) string {
	return why + " (" + w.t.shortPos(n.Pos()) + ")"
}

func (w *treeWalk) block(b *ast.BlockStmt) string {
	if b == nil {
		return ""
	}
	return w.stmts(b.List)
}

func (w *treeWalk) stmts(list []ast.Stmt) string {
	for _, s := range list {
		if why := w.stmt(s); why != "" {
			return why
		}
		// if !ok { return false }: after it, ok is true.
		if i, isIf := s.(*ast.IfStmt); isIf && i.Else == nil && len(i.Body.List) > 0 {
			u, not := ast.Unparen(i.Cond).(*ast.UnaryExpr)
			if _, ends := i.Body.List[len(i.Body.List)-1].(*ast.ReturnStmt); ends && not && u.Op == token.NOT {
				defer w.holds(u.X)()
			}
		}
	}
	return ""
}

// holds takes it that cond is true, until the caller runs the function that it gives:
// o has a value if cond says ok, for o, ok := t.(*T).
func (w *treeWalk) holds(cond ast.Expr) func() {
	var set []types.Object
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			if o := w.ok[w.t.info.Uses[x]]; o != nil && !w.cast[o] {
				w.cast[o] = true
				set = append(set, o)
			}
		case *ast.BinaryExpr:
			if x.Op == token.LAND {
				walk(x.X)
				walk(x.Y)
			}
		}
	}
	walk(cond)
	return func() {
		for _, o := range set {
			w.cast[o] = false
		}
	}
}

func (w *treeWalk) stmt(s ast.Stmt) string {
	switch s := s.(type) {
	case nil:
		return ""
	case *ast.ReturnStmt:
		return w.exprs(s.Results)
	case *ast.BlockStmt:
		return w.block(s)
	case *ast.IfStmt:
		if why := first(w.stmt(s.Init), w.expr(s.Cond), w.stmt(s.Else)); why != "" {
			return why
		}
		defer w.holds(s.Cond)()
		return w.block(s.Body)
	case *ast.EmptyStmt:
		return ""
	case *ast.RangeStmt:
		// for _, err := range e.errs
		if _, ok := w.t.typeOf(s.X).Underlying().(*types.Slice); !ok || !w.isField(s.X) || s.Tok != token.DEFINE {
			return w.no(s, "it has a range other than one over a slice that its receiver holds")
		}
		if id, ok := s.Value.(*ast.Ident); ok && !w.t.assignsVar(s.Body, w.t.info.Defs[id]) {
			w.elem[w.t.info.Defs[id]] = true
		}
		return first(w.expr(s.X), w.block(s.Body))
	case *ast.BranchStmt:
		if s.Label == nil && (s.Tok == token.BREAK || s.Tok == token.CONTINUE) {
			return ""
		}
	case *ast.SwitchStmt:
		if s.Tag != nil {
			if why := first(w.stmt(s.Init), w.expr(s.Tag)); why != "" {
				return why
			}
		} else if why := w.stmt(s.Init); why != "" {
			return why
		}
		for _, c := range s.Body.List {
			cc := c.(*ast.CaseClause)
			for _, e := range cc.List {
				why := w.expr(e)
				if s.Tag != nil {
					why = first(why, w.equal(s.Tag, e))
				}
				if why != "" {
					return why
				}
			}
			if why := w.stmts(cc.Body); why != "" {
				return why
			}
		}
		return ""
	case *ast.TypeSwitchStmt:
		x := w.assertOf(s.Assign)
		if x == nil {
			return w.no(s, "it has a type switch that go2lean does not know")
		}
		if why := first(w.stmt(s.Init), w.expr(x)); why != "" {
			return why
		}
		for _, c := range s.Body.List {
			cc := c.(*ast.CaseClause)
			if o := w.t.info.Implicits[cc]; o != nil && w.isArg(x) && len(cc.List) == 1 {
				w.cast[o] = true
			}
			if why := w.stmts(cc.Body); why != "" {
				return why
			}
		}
		return ""
	case *ast.DeclStmt:
		for _, sp := range s.Decl.(*ast.GenDecl).Specs {
			if v, ok := sp.(*ast.ValueSpec); ok {
				if why := w.exprs(v.Values); why != "" {
					return why
				}
			}
		}
		return ""
	case *ast.AssignStmt:
		return w.assign(s)
	}
	return w.no(s, "it has a statement other than return, if, switch, range and an assignment to a local variable")
}

// assertOf gives x of the statement x.(type) or o := x.(type).
func (w *treeWalk) assertOf(s ast.Stmt) ast.Expr {
	var e ast.Expr
	switch s := s.(type) {
	case *ast.ExprStmt:
		e = s.X
	case *ast.AssignStmt:
		e = s.Rhs[0]
	}
	if a, ok := ast.Unparen(e).(*ast.TypeAssertExpr); ok {
		return a.X
	}
	return nil
}

func (w *treeWalk) assign(s *ast.AssignStmt) string {
	if s.Tok != token.ASSIGN && s.Tok != token.DEFINE {
		return w.no(s, "it has an assignment with an operation")
	}
	for _, l := range s.Lhs {
		switch x := ast.Unparen(l).(type) {
		case *ast.Ident:
			o := w.t.info.ObjectOf(x)
			if x.Name != "_" && !w.local(o) {
				return w.no(l, "it writes the variable "+x.Name)
			}
			if _, isCast := w.cast[o]; w.t.info.Defs[x] == nil && (isCast || w.ok[o] != nil || w.isArg(x)) {
				return w.no(l, "it writes the variable "+x.Name+" again")
			}
		case *ast.StarExpr:
			// *x = e in As: the write of the target.
			if id := w.ident(x.X); w.fd.Name.Name != "As" || id == nil || !w.cast[w.t.info.Uses[id]] {
				return w.no(l, "it writes memory behind a pointer")
			}
		default:
			return w.no(l, "it writes a field or an element")
		}
	}
	if len(s.Lhs) == 2 && len(s.Rhs) == 1 {
		// o, ok := x.(T) does not panic.
		if a, ok := ast.Unparen(s.Rhs[0]).(*ast.TypeAssertExpr); ok {
			o, ok := w.t.info.Defs[w.ident(s.Lhs[0])], w.t.info.Defs[w.ident(s.Lhs[1])]
			if w.isArg(a.X) && o != nil && ok != nil {
				w.cast[o], w.ok[ok] = false, o
			}
			return w.expr(a.X)
		}
	}
	return w.exprs(s.Rhs)
}

func (w *treeWalk) exprs(list []ast.Expr) string {
	for _, e := range list {
		if why := w.expr(e); why != "" {
			return why
		}
	}
	return ""
}

// expr gives why the value e can have an effect, can panic or can change.
func (w *treeWalk) expr(e ast.Expr) string {
	t := w.t
	if tv := t.info.Types[e]; tv.Value != nil || tv.IsNil() {
		return ""
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		return w.variable(x, t.info.Uses[x])
	case *ast.SelectorExpr:
		s := t.info.Selections[x]
		if s == nil {
			return w.variable(x, t.info.Uses[x.Sel]) // pkg.V
		}
		if s.Kind() != types.FieldVal {
			return w.no(x, "it has a method value")
		}
		if s.Indirect() && !(len(s.Index()) == 1 && w.notNil(x.X)) {
			return w.no(x, "it reads through a pointer that is not its receiver")
		}
		return w.expr(x.X)
	case *ast.StarExpr:
		if !w.notNil(x.X) {
			return w.no(x, "it reads through a pointer that is not its receiver")
		}
		return w.expr(x.X)
	case *ast.UnaryExpr:
		if x.Op == token.NOT || x.Op == token.SUB || x.Op == token.ADD || x.Op == token.XOR {
			return w.expr(x.X)
		}
		if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND {
			return w.expr(lit)
		}
	case *ast.CompositeLit:
		for _, el := range x.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			if why := w.expr(el); why != "" {
				return why
			}
		}
		if _, ok := t.typeOf(x).Underlying().(*types.Map); ok {
			return w.no(x, "it makes a map")
		}
		return ""
	case *ast.BinaryExpr:
		if why := w.expr(x.X); why != "" {
			return why
		}
		if x.Op == token.LAND {
			defer w.holds(x.X)()
		}
		if why := w.expr(x.Y); why != "" {
			return why
		}
		switch x.Op {
		case token.EQL, token.NEQ:
			return w.equal(x.X, x.Y)
		case token.LAND, token.LOR, token.LSS, token.LEQ, token.GTR, token.GEQ, token.ADD, token.SUB, token.MUL, token.AND, token.OR, token.XOR, token.AND_NOT:
			return ""
		}
	case *ast.CallExpr:
		return w.call(x)
	}
	return w.no(e, "it has an expression that go2lean does not know to have no effect")
}

// variable gives why a read of the object o can give another value later.
func (w *treeWalk) variable(e ast.Expr, o types.Object) string {
	v, ok := o.(*types.Var)
	switch {
	case !ok:
		return w.no(e, "it uses a function value")
	case w.local(v):
		return ""
	case v.Pkg() == w.t.pkg:
		if why := w.t.varWrite(v); why != "" {
			return w.no(e, "it reads the variable "+v.Name()+", which can change: "+why)
		}
		return ""
	case isStdPath(v.Pkg().Path()) && isError(v.Type()):
		return "" // a sentinel of the standard library
	}
	return w.no(e, "it reads the variable "+v.Name()+" of another package")
}

// local tells if o is a variable of the method: its receiver, its argument, or one that
// it declares.
func (w *treeWalk) local(o types.Object) bool {
	return o != nil && w.fd.Pos() <= o.Pos() && o.Pos() < w.fd.End()
}

// isArg tells if e is the argument of the method.
func (w *treeWalk) isArg(e ast.Expr) bool {
	id := w.ident(e)
	return id != nil && w.sig.Params().Len() == 1 && w.t.info.Uses[id] == w.sig.Params().At(0)
}

// notNil tells if the pointer e is the receiver, which is trusted not to be nil, or
// the argument with its own type (cast).
func (w *treeWalk) notNil(e ast.Expr) bool {
	id := w.ident(e)
	if id == nil {
		return false
	}
	o := w.t.info.Uses[id]
	recv := w.fd.Recv.List[0].Names
	return w.cast[o] || len(recv) == 1 && w.t.info.Defs[recv[0]] == o && !w.t.assignsVar(w.fd.Body, o)
}

// equal gives why x == y can panic: two interface values with one type that == does
// not take. The argument of Is is comparable, as errors.Is checks it.
func (w *treeWalk) equal(x, y ast.Expr) string {
	if isNil(w.t.info, x) || isNil(w.t.info, y) || w.fd.Name.Name == "Is" && (w.isArg(x) || w.isArg(y)) {
		return ""
	}
	for _, e := range []ast.Expr{x, y} {
		if ty := w.t.typeOf(e); ty != nil && opensType(ty, map[types.Type]bool{}) {
			return w.no(x, "it compares interface values")
		}
	}
	return ""
}

// call gives why the call c can have an effect.
func (w *treeWalk) call(c *ast.CallExpr) string {
	t := w.t
	if t.info.Types[c.Fun].IsType() {
		switch t.typeOf(c).Underlying().(type) {
		case *types.Array, *types.Pointer:
			return w.no(c, "it converts to an array or a pointer")
		}
		return w.exprs(c.Args)
	}
	if b, ok := t.builtinName(c); ok && slices.Contains([]string{"len", "cap", "min", "max"}, b) {
		return w.exprs(c.Args)
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil {
		return w.no(c, "it calls a function value or a builtin")
	}
	key := fn.Pkg().Path() + "." + fn.Name()
	switch {
	case fn.Type().(*types.Signature).Recv() != nil:
		return w.no(c, "it calls the method "+fn.Name())
	case pureStdFuncs[key] && !panicStd[key]:
		return w.exprs(c.Args)
	case (key == "errors.Is" || key == "errors.As") && w.fd.Name.Name == fn.Name() && w.isArg(c.Args[1]) &&
		(w.isField(c.Args[0]) || w.ident(c.Args[0]) != nil && w.elem[t.info.Uses[w.ident(c.Args[0])]]):
		// errors.Is(e.err, t): the methods of what the receiver holds, each of which
		// treeCallEffect looks at.
		return w.exprs(c.Args)
	}
	return w.no(c, "it calls "+t.callName(c))
}

// isField tells if e is a field of the receiver.
func (w *treeWalk) isField(e ast.Expr) bool {
	sel, ok := ast.Unparen(e).(*ast.SelectorExpr)
	recv := w.fd.Recv.List[0].Names
	return ok && w.t.info.Selections[sel] != nil && len(recv) == 1 && w.ident(sel.X) != nil && w.t.info.Uses[w.ident(sel.X)] == w.t.info.Defs[recv[0]]
}

// first gives the first of the texts that is not empty.
func first(whys ...string) string {
	for _, w := range whys {
		if w != "" {
			return w
		}
	}
	return ""
}
