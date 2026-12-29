package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

// Functions that a //lean:trusted body gives to the translated code (issue #1393).
//
// A function value of the model never writes its arguments. The translator rejects a
// function literal and a named function that does, but not in the body of a trusted
// function, which it does not translate:
//
//	//lean:trusted
//	func writer() func([]byte) { return func(b []byte) { b[0] = 7 } }
//
// After f(b), with the f of writer, the model has the old b. So a trusted function must not
// give such a function: as a result, in memory that it writes, or as an argument of a
// function value that it gets.

// checkTrustedGives rejects a trusted function that can give the translated code a function
// that writes its argument.
func (f *funcCtx) checkTrustedGives() {
	if !f.t.givesFuncs(f.t.funcObj(f.fd)) {
		return
	}
	f.t.givenWriters(f.fd, func(at ast.Node, what string) {
		what = "the //lean:trusted function " + f.fd.Name.Name + " can give the translated code " + what
		f.t.unsupportedFix(at, what,
			what+": a function value of the model never writes its arguments, so the caller does not see the write (issue #1393)",
			"Give a function that returns the new value, or write the memory in the trusted function itself, through a parameter that is a slice, a map or a pointer.")
	})
}

// givesFuncs tells if the types of fn let its body give its caller a function that gets
// memory: func([]byte) in a result, or in a parameter of a function that it gets.
func (t *translator) givesFuncs(fn *types.Func) (found bool) {
	t.trustedValues(fn, func(ty types.Type, out bool) {
		walkFlow(ty, out, func(ty types.Type, out bool) bool {
			found = found || out && getsVisible(ty)
			return found
		})
	})
	return found
}

// getsVisible tells if ty is a function type with a parameter that can have memory.
func getsVisible(ty types.Type) bool {
	sig, ok := ty.Underlying().(*types.Signature)
	return ok && slices.ContainsFunc(slices.Collect(sig.Params().Variables()), func(p *types.Var) bool { return holdsVisible(p.Type()) })
}

// givesArgs tells if ty is the type of an iterator, or of another function that can give
// memory to a function that it gets.
func givesArgs(ty types.Type) bool {
	sig, ok := ty.Underlying().(*types.Signature)
	return ok && slices.ContainsFunc(slices.Collect(sig.Params().Variables()), func(p *types.Var) bool { return getsVisible(p.Type()) })
}

// findWriters finds the functions of the package that can give their caller a function that
// writes its argument. It is for a package that another one imports: a function that is left
// out of the model there has no other check.
func (t *translator) findWriters() {
	t.writers = map[*types.Func]bool{}
	for changed := true; changed; {
		changed = false
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if fd.Body != nil && !t.writers[fn] && t.givesFuncs(fn) {
				t.givenWriters(fd, func(ast.Node, string) { t.writers[fn], changed = true, true })
			}
		})
	}
}

// givenWriters calls visit for each function value in the body of fd that can write its
// argument, and that the body does more with than to call it. The translator does not leave out
// a function of the package that a trusted body names, so that one has its own check.
func (t *translator) givenWriters(fd *ast.FuncDecl, visit func(at ast.Node, what string)) {
	b := t.newBodyFlow(fd)
	given := slices.DeleteFunc(allParams(t.funcObj(fd).Type().(*types.Signature)), func(p *types.Var) bool {
		return slices.ContainsFunc(b.uses[p], b.assigned)
	})
	fromStd := func(e ast.Expr) bool {
		c, ok := ast.Unparen(e).(*ast.CallExpr)
		return ok && t.isStdCall(c)
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			if b.gives(n) && getsVisible(t.typeOf(n)) && t.litWrites(n, given) {
				visit(n, "a function literal that can write or keep its argument")
			}
		case *ast.RangeStmt:
			// The body of the loop is a function that n.X gets.
			if !isFuncType(t.typeOf(n.X)) || fromStd(n.X) {
				return true
			}
			for _, e := range []ast.Expr{n.Key, n.Value} {
				if id, ok := e.(*ast.Ident); ok && id.Name != "_" {
					if v := t.info.ObjectOf(id).(*types.Var); holdsVisible(v.Type()) && b.param(v)&^usedHeld != 0 {
						visit(id, "a loop body that can write or keep its variable "+id.Name)
					}
				}
			}
		case *ast.CallExpr:
			// slices.Collect(g) and maps.Insert(m, g) keep the memory that g gives them.
			if t.info.Types[n.Fun].IsType() || !t.isStdCall(n) {
				return true
			}
			for _, a := range n.Args {
				if givesArgs(t.typeOf(a)) && !fromStd(a) {
					visit(a, "a function of the library that can keep what the iterator gives it")
				}
			}
		case *ast.Ident:
			switch o := t.info.Uses[n].(type) {
			case *types.Var:
				if isGlobalVar(o) && (o.Pkg() != t.pkg || t.writers != nil) && b.gives(b.named(n)) && getsVisible(o.Type()) {
					visit(n, "the function in "+o.Name()+", which go2lean does not know")
				}
			case *types.Func:
				if e := b.named(n); b.gives(e) && getsVisible(t.typeOf(e)) && t.funcWrites(e, o) {
					visit(n, "the function "+o.Name()+", which can write its argument")
				} else if t.isWriter(o.Origin()) {
					visit(n, "a function from "+o.Pkg().Name()+"."+o.Name()+" that can write its argument")
				}
			}
		}
		return true
	})
}

// isWriter tells if findWriters has fn, a function of the program.
func (t *translator) isWriter(fn *types.Func) bool {
	if !t.isDep(fn.Pkg()) {
		return t.writers[fn]
	}
	t.depInOut(fn) // analyses the package
	s := t.opts.depSum[fn.Pkg().Path()][funcKey(fn)]
	return s == nil || s.writer
}

// named gives the expression that names a function or a variable by id: x.id, or id[T].
func (b *bodyFlow) named(id *ast.Ident) ast.Expr {
	e := ast.Expr(id)
	if sel, ok := b.parent[e].(*ast.SelectorExpr); ok && sel.Sel == id {
		e = sel
	}
	switch p := b.parent[e].(type) {
	case *ast.IndexExpr:
		if p.X == e {
			e = p
		}
	case *ast.IndexListExpr:
		e = p
	}
	return e
}

// gives tells if the body does more with e, a function value or a local variable that has
// one, than to call it, or to give it to a function that only calls it.
func (b *bodyFlow) gives(e ast.Expr) bool {
	t := b.t
	up := b.parent[e]
	for {
		p, ok := up.(*ast.ParenExpr)
		if !ok {
			break
		}
		e, up = p, b.parent[p]
	}
	to := func(l ast.Expr) bool {
		id, ok := l.(*ast.Ident)
		if !ok {
			return true
		}
		if id.Name == "_" {
			return false
		}
		v, ok := t.info.ObjectOf(id).(*types.Var)
		if !ok || isGlobalVar(v) || b.results[v] {
			return true
		}
		if b.follows[v] {
			return false
		}
		b.follows[v] = true
		defer delete(b.follows, v)
		return slices.ContainsFunc(b.uses[v], func(u *ast.Ident) bool {
			as, ok := b.parent[u].(*ast.AssignStmt)
			return !(ok && slices.Contains(as.Lhs, ast.Expr(u))) && b.gives(u)
		})
	}
	switch p := up.(type) {
	case *ast.CallExpr:
		if p.Fun == e {
			return false
		}
		if t.info.Types[p.Fun].IsType() {
			return b.gives(p)
		}
		fn, i := t.callee(p), slices.Index(p.Args, e)
		if fn == nil {
			return true
		}
		if !t.isStd(fn) {
			return !t.onlyCalls(fn, i)
		}
		if fn.Type().(*types.Signature).Recv() != nil {
			i++
		}
		// The library calls it, but a sync.Map or an atomic can have it for later.
		return t.keepsArgs(fn) || !isFuncType(paramType(fn, p, i)) || hiding(fn.Type().(*types.Signature).Results(), func() bool { return false })
	case *ast.AssignStmt:
		if i := slices.Index(p.Rhs, e); i >= 0 && len(p.Lhs) == len(p.Rhs) {
			return to(p.Lhs[i])
		}
	case *ast.ValueSpec:
		if i := slices.Index(p.Values, e); i >= 0 && len(p.Names) == len(p.Values) {
			return to(p.Names[i])
		}
	case *ast.BinaryExpr, *ast.ExprStmt:
		return false // f == nil
	case *ast.RangeStmt:
		return p.X != e
	}
	return true
}

// litWrites tells if the function literal lit can write its argument. It looks at lit as at
// a function of the package. given are the parameters of the function around it that
// nothing assigns.
func (t *translator) litWrites(lit *ast.FuncLit, given []*types.Var) bool {
	id := &ast.Ident{NamePos: lit.Pos(), Name: "func"}
	t.info.Defs[id] = types.NewFunc(lit.Pos(), t.pkg, id.Name, t.typeOf(lit).(*types.Signature))
	defer delete(t.info.Defs, id)
	return t.bodyWrites(&ast.FuncDecl{Name: id, Type: lit.Type, Body: lit.Body}, given)
}

// bodyWrites tells if fd can write the memory of a parameter. The functions in its parameters
// and in given come from the translated code, so they do not.
func (t *translator) bodyWrites(fd *ast.FuncDecl, given []*types.Var) bool {
	b := t.newBodyFlow(fd)
	ps := slices.Collect(t.funcObj(fd).Type().(*types.Signature).Params().Variables())
	for _, p := range append(ps, given...) {
		if !slices.ContainsFunc(b.uses[p], b.assigned) {
			b.given = append(b.given, p)
		}
	}
	return slices.ContainsFunc(ps, func(p *types.Var) bool {
		return b.param(p)&(usedWrite|usedAppend) != 0
	})
}

// funcWrites tells if the function value e, which names fn, can write the memory of an
// argument. The receiver is one for (*T).set, and not for x.set.
func (t *translator) funcWrites(e ast.Expr, fn *types.Func) bool {
	fn = fn.Origin()
	sig := fn.Type().(*types.Signature)
	sel, _ := e.(*ast.SelectorExpr)
	isExpr := sel != nil && t.info.Selections[sel] != nil && t.info.Selections[sel].Kind() == types.MethodExpr
	if t.isStd(fn) || t.otherModule(fn.Pkg()) {
		r, ok := stdReadsOf(fn)
		return !ok || r.from > 0 || r.to > 0
	}
	if fd := t.declOf(fn); fd != nil && fd.Body != nil {
		return t.bodyWrites(fd, nil) || isExpr && t.paramUse(fn, 0)&(usedWrite|usedAppend) != 0
	}
	for i, p := range allParams(sig) {
		if (isExpr || p != sig.Recv()) && t.paramUse(fn, i)&(usedWrite|usedAppend) != 0 {
			return true
		}
	}
	return false
}
