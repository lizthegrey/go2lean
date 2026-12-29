package translate

import (
	"go/ast"
	"go/token"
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
	if !f.t.givesFuncs(f.t.funcObj(f.fd), true) {
		return
	}
	f.t.givenWriters(f.fd, func(at ast.Node, what string) {
		f.t.writerReject(at, "the //lean:trusted function "+f.fd.Name.Name+" can give the translated code "+what)
	})
}

func (t *translator) writerReject(at ast.Node, what string) {
	t.unsupportedFix(at, what,
		what+": a function value of the model never writes its arguments, so the caller does not see the write (issue #1393)",
		"Give a function that returns the new value, or write the memory in the trusted function itself, through a parameter that is a slice, a map or a pointer.")
}

// givesFuncs tells if the types of fn let its body give its caller a function that gets
// memory: func([]byte) in a result, in memory that a parameter leads to, or in a parameter of
// a function that it gets. The receiver counts only with recv.
func (t *translator) givesFuncs(fn *types.Func, recv bool) bool {
	return holdsWriter(fn.Type().(*types.Signature).Results(), t.typeArgs) || t.givesParams(fn, recv, t.typeArgs)
}

// givesParams is givesFuncs without the results.
func (t *translator) givesParams(fn *types.Func, recv, params bool) bool {
	sig := fn.Type().(*types.Signature)
	return slices.ContainsFunc(allParams(sig), func(p *types.Var) bool {
		return (recv || p != sig.Recv()) && (flowsWriter(p.Type(), false, params) || !t.isStd(fn) && fillable(p.Type(), params))
	})
}

// getsVisible tells if ty is a function type with a parameter that can have memory.
func getsVisible(ty types.Type) bool {
	sig, ok := ty.Underlying().(*types.Signature)
	return ok && slices.ContainsFunc(slices.Collect(sig.Params().Variables()), func(p *types.Var) bool { return holdsVisible(p.Type()) })
}

// flowsWriter tells if a trusted function can give such a function through a value of type ty
// that it gives (out) or gets. With params, a type parameter can be one.
func flowsWriter(ty types.Type, out, params bool) (found bool) {
	walkFlow(ty, out, func(ty types.Type, out bool) bool {
		found = found || out && (getsVisible(ty) || params && isTypeParam(ty))
		return found
	})
	return found
}

// holdsWriter tells if a value of type ty can have such a function in it.
func holdsWriter(ty types.Type, params bool) bool { return flowsWriter(ty, true, params) }

// fillable tells if code that gets a value of type ty can put such a function in memory that
// the giver of the value has too.
func fillable(ty types.Type, params bool) (found bool) {
	typesIn(ty, func(ty types.Type) {
		if isTypeParam(ty) {
			found = found || params
			return
		}
		switch ty.Underlying().(type) {
		case *types.Pointer, *types.Slice, *types.Map, *types.Chan:
			found = found || holdsWriter(ty, params)
		}
	})
	return found
}

// givesArgs tells if ty is the type of an iterator, or of another function that can give
// memory to a function that it gets.
func givesArgs(ty types.Type) bool {
	sig, ok := ty.Underlying().(*types.Signature)
	return ok && slices.ContainsFunc(slices.Collect(sig.Params().Variables()), func(p *types.Var) bool { return getsVisible(p.Type()) })
}

// writesThroughT tells if the trusted function fd can give such a function as a value of a
// type parameter: func Get[T any]() T. The caller has the type argument (checkHandOut).
func (t *translator) writesThroughT(fd *ast.FuncDecl) (found bool) {
	fn := t.funcObj(fd)
	if sig := fn.Type().(*types.Signature); fd.Body == nil || sig.TypeParams().Len() == 0 && sig.RecvTypeParams().Len() == 0 {
		return false
	}
	defer func(old bool) { t.typeArgs = old }(t.typeArgs)
	t.typeArgs = true
	if t.givesFuncs(fn, true) {
		t.givenWriters(fd, func(ast.Node, string) { found = true })
	}
	return found
}

// findWriters finds the functions of the package that can give their caller a function that
// writes its argument. It is for a package that another one imports: a function that is left
// out of the model there has no other check.
func (t *translator) findWriters() {
	t.writers, t.typeArgs = map[*types.Func]bool{}, true
	for changed := true; changed; {
		changed = false
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if fd.Body != nil && !t.writers[fn] && t.givesFuncs(fn, true) {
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
	// Code that go2lean does not see can put a function behind a pointer in an interface:
	// errors.As(err, &f), or a method of the program.
	fromCaller := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok || t.writers != nil {
			return false
		}
		v, ok := t.info.ObjectOf(id).(*types.Var)
		return ok && slices.Contains(given, v)
	}
	fill := func(e ast.Expr) {
		if isTypeParam(t.typeOf(e)) && fromCaller(e) {
			return // checkTrustedWrites has the memory of a T
		}
		if fillable(t.typeOf(e), t.typeArgs) {
			visit(e, "what other code puts in memory that it gets in an interface")
		}
	}
	t.intoInterface(fd.Body, t.funcObj(fd).Type().(*types.Signature), fill)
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
				if e == nil {
					continue
				}
				id, ok := ast.Unparen(e).(*ast.Ident)
				if !ok {
					if holdsVisible(t.typeOf(e)) {
						visit(e, "a loop body that can keep what the iterator gives it")
					}
					continue
				}
				if id.Name == "_" {
					continue
				}
				v, harmless := t.info.ObjectOf(id).(*types.Var), usedHeld
				if s, ok := v.Type().Underlying().(*types.Slice); ok && noPointer(s.Elem()) {
					harmless |= opaqueWrite // a slice of numbers has no memory in it
				}
				if holdsVisible(v.Type()) && b.param(v)&^harmless != 0 {
					visit(id, "a loop body that can write or keep its variable "+id.Name)
				}
			}
		case *ast.CallExpr:
			// slices.Collect(g) and maps.Insert(m, g) keep the memory that g gives them.
			if t.info.Types[n.Fun].IsType() || !t.isStdCall(n) {
				return true
			}
			fn, args := t.callee(n), n.Args
			if fn.Type().(*types.Signature).Recv() != nil {
				args = append([]ast.Expr{nil}, args...)
			}
			for i, a := range args {
				if a == nil {
					continue
				}
				if ty := paramType(fn, n, i); types.IsInterface(ty) && !isTypeParam(ty) {
					fill(a)
				}
				if givesArgs(t.typeOf(a)) && !fromStd(a) {
					visit(a, "a function of the library that can keep what the iterator gives it")
				}
			}
		case *ast.TypeAssertExpr:
			if n.Type != nil && !fromCaller(n.X) && holdsWriter(t.typeOf(n.Type), t.typeArgs) && b.gives(n) {
				visit(n, "the function in an interface, which go2lean does not know")
			}
		case *ast.CaseClause:
			if v, ok := t.info.Implicits[n].(*types.Var); ok && holdsWriter(v.Type(), t.typeArgs) && slices.ContainsFunc(b.uses[v], func(id *ast.Ident) bool { return b.gives(id) }) {
				visit(n, "the function in an interface, which go2lean does not know")
			}
		case *ast.Ident:
			switch o := t.info.Uses[n].(type) {
			case *types.Var:
				if isGlobalVar(o) && (o.Pkg() != t.pkg || t.writers != nil) && holdsWriter(o.Type(), t.typeArgs) && b.gives(b.named(n)) {
					visit(n, "the function in "+o.Name()+", which go2lean does not know")
				}
			case *types.Func:
				e := b.named(n)
				c, ok := b.parent[e].(*ast.CallExpr)
				call := ok && c.Fun == e
				if b.gives(e) && getsVisible(t.typeOf(e)) && t.funcWrites(e, o) {
					visit(n, "the function "+o.Name()+", which can write its argument")
				} else if t.isWriter(o.Origin()) && t.instGives(n, o) && (!call || t.givesParams(o.Origin(), true, true) || b.gives(c)) || t.typeArgs && t.isBoundMethod(e) {
					visit(n, "a function from "+o.Pkg().Name()+"."+o.Name()+" that can write its argument")
				} else if call && t.isStd(o) && holdsWriter(t.typeOf(c), t.typeArgs) && b.gives(c) &&
					!slices.ContainsFunc(c.Args, func(a ast.Expr) bool { return holdsWriter(t.typeOf(a), t.typeArgs) }) {
					visit(n, "a function from "+o.Pkg().Name()+"."+o.Name()+", which go2lean does not know") // errors.AsType
				}
			}
		}
		return true
	})
}

// isWriter tells if findWriters or findHandOut has fn, a function of the program.
func (t *translator) isWriter(fn *types.Func) bool {
	if r := fn.Type().(*types.Signature).Recv(); r != nil && types.IsInterface(r.Type()) {
		return !t.isStd(fn) && t.givesFuncs(fn, false)
	}
	if !t.isDep(fn.Pkg()) {
		return t.writers[fn] || t.handOut[fn]&writes != 0
	}
	t.depInOut(fn) // analyses the package
	s := t.opts.depSum[fn.Pkg().Path()][funcKey(fn)]
	return s == nil || s.writer
}

// instGives tells if the use id of the function fn can give such a function, for an fn that
// isWriter has. A generic one can do it only for some type arguments.
func (t *translator) instGives(id *ast.Ident, fn *types.Func) bool {
	args := t.info.Instances[id].TypeArgs
	if r := fn.Type().(*types.Signature).Recv(); r != nil {
		ty := types.Unalias(r.Type())
		if p, ok := ty.(*types.Pointer); ok {
			ty = types.Unalias(p.Elem())
		}
		if n, ok := ty.(*types.Named); ok {
			args = n.TypeArgs()
		}
	}
	if args.Len() == 0 {
		return true
	}
	for a := range args.Types() {
		if holdsWriter(a, t.typeArgs) {
			return true
		}
	}
	sig := fn.Origin().Type().(*types.Signature)
	return holdsWriter(sig.Results(), false) || slices.ContainsFunc(allParams(sig), func(p *types.Var) bool {
		return holdsWriter(p.Type(), false) || flowsWriter(p.Type(), false, false)
	})
}

// isBoundMethod tells if e is x.m, for an x whose type is a type parameter.
func (t *translator) isBoundMethod(e ast.Expr) bool {
	sel, ok := e.(*ast.SelectorExpr)
	return ok && t.info.Selections[sel] != nil && holdsTypeParam(t.info.Selections[sel].Recv()) && types.IsInterface(t.info.Selections[sel].Recv())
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

// gives tells if the body does more with e, a function value or a place that has one, than to
// call it, or to give it to a function that only calls it.
func (b *bodyFlow) gives(e ast.Expr) bool {
	t := b.t
	up := b.parent[e]
	for {
		part := false
		switch p := up.(type) {
		case *ast.ParenExpr, *ast.StarExpr, *ast.TypeAssertExpr:
			part = true
		case *ast.UnaryExpr:
			part = p.Op == token.ARROW
		case *ast.IndexExpr:
			part = p.X == e
		case *ast.SliceExpr:
			part = p.X == e
		case *ast.SelectorExpr:
			if s := t.info.Selections[p]; s != nil && s.Kind() == types.MethodVal {
				c, ok := b.parent[p].(*ast.CallExpr)
				return t.givesFuncs(s.Obj().(*types.Func), false) || ok && b.fills(c)
			}
			part = true
		}
		if !part {
			break
		}
		e = up.(ast.Expr)
		up = b.parent[e]
		if tv, ok := t.info.Types[e]; ok && !holdsWriter(tv.Type, t.typeArgs) && !givesArgs(tv.Type) {
			return false // s.n, for a struct with a function and a number
		}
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
		if ok && !holdsWriter(v.Type(), t.typeArgs) && !givesArgs(v.Type()) {
			return false // the index of a range
		}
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
			return t.callee(p) == nil && b.fills(p) || holdsWriter(t.typeOf(p), t.typeArgs) && b.gives(p)
		}
		if isBuiltinCall(t.info, p, "len") || isBuiltinCall(t.info, p, "cap") {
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
		// The library calls it, but a sync.Map or a sync.OnceValue can have it for later.
		return !isFuncType(paramType(fn, p, i)) || hiding(fn.Type().(*types.Signature).Results(), func() bool { return false })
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
		if p.X != e {
			return true
		}
		if isFuncType(t.typeOf(e)) {
			return false
		}
		return slices.ContainsFunc([]ast.Expr{p.Key, p.Value}, func(l ast.Expr) bool {
			return l != nil && to(l)
		})
	}
	return true
}

// fills tells if a function that go2lean does not know gets memory in the call c that can
// have a function in it.
func (b *bodyFlow) fills(c *ast.CallExpr) bool {
	return slices.ContainsFunc(c.Args, func(a ast.Expr) bool { return fillable(b.t.typeOf(a), b.t.typeArgs) })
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
