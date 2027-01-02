package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

// Package-level variables in the hands of function values that go2lean does not see
// (issue #1351).
//
// A package-level variable that no code writes is a constant of the model. In
//
//	func each(f func([]byte)) { f(table[:]) }
//
// each gives its memory to f. The translator rejects a literal and a named function that
// writes its arguments, but a //lean:trusted function, or code that is left out of the
// model, can give each a function that does. So such a call is an error, unless each
// caller is translated and gives a function value that go2lean knows (unseencode.go).
//
// A panic gives its value away in the same way (issue #1363): a //lean:trusted function, or
// code that go2lean does not translate, can recover the value and write its memory. The value
// goes past the callers, so it is an error whoever they are.
//
// codeRun has the summary: which function values get the memory of a parameter, and which
// get the memory of a package-level variable.

// memFlow follows the memory of some variables in a body.
type memFlow struct {
	*codeBody
	from func(*types.Var) bool // the variables that have the memory
	held map[*types.Var]bool   // the local variables that can have it too
	// visit gets the function values that get the memory at a node.
	visit func(at ast.Node, u codeUse)
	// code says that a function has the memory of each variable that it uses. That is so for
	// a panic: the code that recovers a function can call it, and write what it gives.
	code bool
}

// findCodeGets computes codeRun.gets and codeRun.table: a least fixed point. A function
// that runs only code that go2lean knows has none. It is not a part of findCodeRuns, since
// it needs the summaries of the functions (callKeeps), which can report errors: they must
// come after dropFailedUnreachable.
func (t *translator) findCodeGets() {
	var bodies []*codeBody
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if fd.Body != nil && t.runsUnseen(fn) {
			bodies = append(bodies, t.newCodeBody(fn, fd.Type, fd.Body))
		}
	})
	for changed := true; changed; {
		changed = false
		for _, b := range bodies {
			r := t.codeRuns[b.fn]
			sig := b.fn.Type().(*types.Signature)
			for i := -1; i < sig.Params().Len(); i++ {
				p := sig.Recv()
				if i >= 0 {
					p = sig.Params().At(i)
				}
				if p == nil {
					continue
				}
				var u codeUse
				b.handed(func(v *types.Var) bool { return v == p }, false, func(_ ast.Node, o codeUse) { u.add(o) })
				if !u.same(r.gets[i]) {
					if r.gets == nil {
						r.gets = map[int]codeUse{}
					}
					r.gets[i], changed = u, true
				}
			}
			var u codeUse
			b.handed(t.isConstVar, true, func(_ ast.Node, o codeUse) { u.add(o) })
			if !u.same(r.table) {
				r.table, changed = u, true
			}
		}
	}
}

// runsUnseen tells if fn can run a function value that go2lean does not know, or one that
// a //lean:trusted function gave, or can panic with memory.
func (t *translator) runsUnseen(fn *types.Func) bool {
	r := t.codeRuns[fn]
	return r != nil && r.runs.any()
}

// isConstVar tells if v is a package-level variable of the package with memory that the
// model has as a constant. Another package cannot give the memory of one that it exports
// to a function: then it is not a constant of its model (issue #721).
func (t *translator) isConstVar(v *types.Var) bool {
	return isGlobalVar(v) && v.Pkg() == t.pkg && !t.isStateObj(v) && (!isError(v.Type()) || t.varHoldsMemory(v))
}

// handed calls visit with the function values that get the memory of the variables from.
// With table, these are the package-level variables, so a function of the program can
// have the memory with no argument.
func (b *codeBody) handed(from func(*types.Var) bool, table bool, visit func(ast.Node, codeUse)) {
	b.flow(&memFlow{codeBody: b, from: from, visit: visit}, table)
	b.flow(&memFlow{codeBody: b, from: from, code: true, visit: func(at ast.Node, u codeUse) {
		if u.panics {
			visit(at, codeUse{panics: true})
		}
	}}, table)
}

func (b *codeBody) flow(m *memFlow, table bool) {
	m.held = map[*types.Var]bool{}
	for n := -1; n != len(m.held); {
		n = len(m.held)
		var stack []ast.Node
		ast.Inspect(b.body, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			switch n := n.(type) {
			case *ast.Ident:
				switch o := b.t.info.Uses[n].(type) {
				case *types.Var:
					if m.from(o) || m.held[o] {
						m.follow(n, stack)
						m.capture(o, stack)
					}
				case *types.Func:
					if table {
						m.name(n, o, stack)
					}
				}
			case *ast.CallExpr:
				if table {
					m.calls(n)
				}
			}
			stack = append(stack, n)
			return true
		})
	}
}

// capture follows the function literals around a use of o, a variable of the code around them.
func (m *memFlow) capture(o *types.Var, stack []ast.Node) {
	for i, n := range stack {
		if lit, ok := n.(*ast.FuncLit); ok && m.code && !within(lit, o.Pos()) {
			m.follow(lit, stack[:i])
		}
	}
}

// give is visit for a call that gives the memory to the function values u. Those that are
// literals of this body, or functions that it names, have it in their parameters then.
func (m *memFlow) give(at ast.Node, u codeUse) {
	m.visit(at, u)
	called := map[*ast.Ident]bool{}
	away := m.elsewhere(at)
	ast.Inspect(m.body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			if away[n] {
				return true
			}
			ps := m.t.typeOf(n).(*types.Signature).Params()
			for i := range ps.Len() {
				m.hold(ps.At(i))
			}
		case *ast.CallExpr:
			called[calleeIdent(n)] = true
		case *ast.Ident:
			if fn, ok := m.t.info.Uses[n].(*types.Func); ok && !called[n] {
				if r := m.t.codeRunOf(fn); r != nil {
					for _, u := range r.gets {
						if u.any() {
							m.visit(n, codeUse{open: true, panics: u.panics})
						}
					}
				}
			}
		}
		return true
	})
}

// elsewhere gives the literals of the body that the call at cannot run: each is the only
// value of a local variable, which the body only calls, and not in at.
func (m *memFlow) elsewhere(at ast.Node) map[*ast.FuncLit]bool {
	lits := map[types.Object]*ast.FuncLit{}
	for o, vs := range m.vals {
		if _, param := m.params[o]; !param && len(vs) == 1 && vs[0] != nil {
			if lit, ok := ast.Unparen(vs[0]).(*ast.FuncLit); ok {
				lits[o] = lit
			}
		}
	}
	calls := map[*ast.Ident]bool{}
	ast.Inspect(m.body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && n != at {
				calls[id] = true
			}
		case *ast.Ident:
			if o := m.t.info.Uses[n]; !calls[n] {
				delete(lits, o)
			}
		}
		return true
	})
	out := map[*ast.FuncLit]bool{}
	for _, lit := range lits {
		out[lit] = true
	}
	return out
}

// calls looks at a call of a function that itself gives the memory of a package-level
// variable to a function value.
func (m *memFlow) calls(c *ast.CallExpr) {
	fn := m.t.callee(c)
	if fn == nil {
		return
	}
	fns := []*types.Func{fn}
	if types.IsInterface(typeOfRecv(fn)) {
		fns = m.t.namedMethods(fn.Name())
	}
	for _, fn := range fns {
		if r := m.t.codeRunOf(fn); r != nil && r.table.any() {
			m.give(c, m.at(c, r.table))
		}
	}
}

// name looks at a function that itself gives the memory of a package-level variable to a
// function value, as a value: code that go2lean does not see can call it.
func (m *memFlow) name(id *ast.Ident, fn *types.Func, stack []ast.Node) {
	if r := m.t.codeRunOf(fn); r == nil || !r.table.any() {
		return
	}
	for _, n := range stack {
		if c, ok := n.(*ast.CallExpr); ok && calleeIdent(c) == id {
			return
		}
	}
	m.visit(id, codeUse{open: true})
}

// hold records that the local variable v can have the memory.
func (m *memFlow) hold(v types.Object) {
	if v, ok := v.(*types.Var); ok && !isGlobalVar(v) && m.canHold(v.Type()) {
		m.held[v] = true
	}
}

// holdIn records that the variable around the place l can have the memory.
func (m *memFlow) holdIn(l ast.Expr) {
	for l != nil {
		switch x := ast.Unparen(l).(type) {
		case *ast.Ident:
			if o := m.t.info.ObjectOf(x); o != nil {
				m.hold(o)
			}
			return
		case *ast.SelectorExpr:
			l = x.X
		case *ast.IndexExpr:
			l = x.X
		case *ast.SliceExpr:
			l = x.X
		case *ast.StarExpr:
			l = x.X
		case *ast.UnaryExpr:
			l = x.X
		case *ast.TypeAssertExpr:
			l = x.X
		default:
			return
		}
	}
}

// holds tells if the value of e can have memory of the variable that it reads.
func (m *memFlow) holds(e ast.Expr) bool {
	ty := m.t.typeOf(e)
	if c, ok := e.(*ast.CallExpr); ok && m.t.info.Types[c.Fun].IsType() && isError(ty) {
		return m.holds(c.Args[0]) // panic(error(e)): the translator does not look at the conversion
	}
	if tup, ok := ty.(*types.Tuple); ok {
		for i := range tup.Len() {
			if m.canHold(tup.At(i).Type()) {
				return true
			}
		}
		return false
	}
	return ty != nil && m.canHold(ty)
}

// canHold tells if a value of type ty can have the memory. An error of the model has no
// function in it.
func (m *memFlow) canHold(ty types.Type) bool {
	if m.code {
		return !isError(ty) && (holdsFuncOnly(ty) || holdsMemory(ty, map[types.Type]bool{}))
	}
	return holdsMemory(ty, map[types.Type]bool{})
}

// follow follows the value of e, a use of a variable with the memory, to the places that
// get the memory. stack has the nodes around e.
func (m *memFlow) follow(e ast.Expr, stack []ast.Node) {
	t := m.t
	plainError := false // e is a call whose error does not have the memory
	for i := len(stack) - 1; i >= 0; i-- {
		// A place in the variable, or its address: table[:], &table[0], s.rows[1].
		switch x := stack[i].(type) {
		case *ast.ParenExpr:
			e = x
			continue
		case *ast.StarExpr:
			e = x
			continue
		case *ast.TypeAssertExpr:
			if x.Type == nil { // switch v := e.(type)
				for _, c := range stack[max(i-2, 0)].(*ast.TypeSwitchStmt).Body.List {
					if o := t.info.Implicits[c]; o != nil {
						m.hold(o)
					}
				}
				return
			}
			e = x
			continue
		case *ast.UnaryExpr:
			e = x
			continue
		case *ast.SelectorExpr:
			if sel := t.info.Selections[x]; sel == nil || sel.Kind() != types.MethodVal {
				e = x
				continue
			}
			// The receiver of a method: x.M() can take the address of x.
			for i--; i >= 0; i-- {
				if _, ok := stack[i].(*ast.ParenExpr); !ok {
					break
				}
			}
			c, ok := stack[max(i, 0)].(*ast.CallExpr)
			if !ok || ast.Unparen(c.Fun) != x {
				if r := t.codeRunOf(t.info.Uses[x.Sel].(*types.Func)); r != nil && r.gets[-1].any() {
					m.visit(x, codeUse{open: true})
				}
				if m.code {
					e = stack[i+1].(ast.Expr) // the method value has its receiver
					i++
					continue
				}
				return
			}
			if !m.call(c, x.X, -1) {
				return
			}
			plainError = t.plainStdError(c, x.X)
			e = c
			continue
		case *ast.IndexExpr:
			if x.X != e {
				return
			}
			e = x
			continue
		case *ast.SliceExpr:
			if x.X != e {
				return
			}
			e = x
			continue
		}
		if !m.holds(e) || plainError && isError(t.typeOf(e)) {
			return
		}
		switch x := stack[i].(type) {
		case *ast.KeyValueExpr:
			i--
			lit, ok := stack[i].(*ast.CompositeLit)
			if !ok {
				return
			}
			e = lit
		case *ast.CompositeLit:
			e = x
		case *ast.CallExpr:
			j := slices.Index(x.Args, e)
			if j < 0 || !m.call(x, e, j) {
				return
			}
			plainError = t.plainStdError(x, e)
			e = x
		case *ast.AssignStmt:
			j := slices.Index(x.Rhs, e)
			if j < 0 {
				return
			}
			for k, l := range x.Lhs {
				if len(x.Lhs) != len(x.Rhs) && !(plainError && isErrorPlace(t, l)) || len(x.Lhs) == len(x.Rhs) && k == j {
					m.holdIn(l)
				}
			}
			return
		case *ast.ValueSpec:
			j := slices.Index(x.Values, e)
			for k, id := range x.Names {
				if len(x.Names) != len(x.Values) && !(plainError && isErrorPlace(t, id)) || len(x.Names) == len(x.Values) && k == j {
					m.holdIn(id)
				}
			}
			return
		case *ast.RangeStmt:
			if x.X == e {
				m.holdIn(x.Key)
				m.holdIn(x.Value)
			}
			return
		case *ast.SendStmt:
			m.holdIn(x.Chan)
			return
		default:
			return
		}
	}
}

// isErrorPlace tells if l is a variable or a place of type error.
func isErrorPlace(t *translator, l ast.Expr) bool {
	if id, ok := ast.Unparen(l).(*ast.Ident); ok {
		o := t.info.ObjectOf(id)
		return o != nil && isError(o.Type())
	}
	return isError(t.typeOf(l))
}

// plainStdError tells if c calls a function of the standard library whose error has no
// memory of the argument e: strconv.Atoi(names[0]). It is one with a model that keeps no
// argument, or one of stdReads or libraryWrites. Others can keep it: the error of net.DialUDP has the
// address. e must not hold an error or a value of the program, and no method of the program
// can put it in the error.
func (t *translator) plainStdError(c *ast.CallExpr, e ast.Expr) bool {
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || !t.isStd(fn) || types.IsInterface(typeOfRecv(fn)) || fn.Pkg().Path() == "errors" {
		return false
	}
	_, reads := stdReadsOf(fn)
	return (reads || t.stdKeepsNone(fn) || slices.Contains(libraryWrites, fn.Pkg().Path()+"."+funcKey(fn))) &&
		!t.holdsInterface(t.typeOf(e)) && !t.holdsError(t.typeOf(e)) && !t.givesError(c)
}

// call looks at the call c, whose argument j (the receiver is -1) is e and has the memory.
// It tells if a result can have the memory too.
func (m *memFlow) call(c *ast.CallExpr, e ast.Expr, j int) bool {
	t := m.t
	if tv := t.info.Types[c.Fun]; tv.IsType() {
		return true
	} else if tv.IsBuiltin() {
		switch elems := c.Ellipsis.IsValid() || isBuiltinCall(t.info, c, "copy"); {
		case isBuiltinCall(t.info, c, "panic"):
			m.visit(c, codeUse{panics: true})
		case isBuiltinCall(t.info, c, "new"):
			return true // new(e) has a copy of e
		case isBuiltinCall(t.info, c, "append"):
			return j == 0 || !elems || m.elemsHold(e)
		case elems && j == 1 && m.elemsHold(e):
			m.holdIn(c.Args[0])
		}
		return false
	}
	fn := t.callee(c)
	if fn == nil {
		m.give(c, m.value(c.Fun))
		return true
	}
	if types.IsInterface(typeOfRecv(fn)) {
		for _, f := range t.namedMethods(fn.Name()) {
			m.gets(c, f, j)
		}
		m.others(c, e)
		return true
	}
	if t.codeRunOf(fn) != nil {
		m.gets(c, fn, j)
		if !t.callKeeps(c, e) {
			return false
		}
		m.others(c, e)
		return true
	}
	// The library gives the elements to a function that it gets: slices.IndexFunc(t, f).
	takes := false
	u := m.args(c, func(a ast.Expr) codeUse {
		if !getsMemory(t.typeOf(a)) {
			return codeUse{}
		}
		takes = true
		return m.arg(a)
	})
	if takes {
		m.give(c, u)
	}
	if !t.stdKeepsNone(fn) {
		m.others(c, e)
	}
	r, ok := stdReadsOf(fn)
	return !ok || r.alias || m.elemsHold(e) // slices.Clone gives new memory
}

// gets looks at a call of fn, a function of the program, with the memory in the argument j.
func (m *memFlow) gets(c *ast.CallExpr, fn *types.Func, j int) {
	r := m.t.codeRunOf(fn)
	if r == nil {
		return
	}
	sig := fn.Type().(*types.Signature)
	if last := sig.Params().Len() - 1; sig.Variadic() && j > last {
		j = last
	}
	if u := r.gets[j]; u.any() {
		m.give(c, m.at(c, u))
	}
}

// others records that the call c can put the memory of e in its other arguments.
func (m *memFlow) others(c *ast.CallExpr, e ast.Expr) {
	args := c.Args
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && m.t.info.Selections[sel] != nil {
		args = append([]ast.Expr{sel.X}, args...)
	}
	for _, a := range args {
		if a != e {
			m.holdIn(a)
		}
	}
}

// elemsHold tells if the elements of e, a slice, an array or a map, can hold memory.
func (m *memFlow) elemsHold(e ast.Expr) bool {
	ty := m.t.typeOf(e).Underlying()
	if p, ok := ty.(*types.Pointer); ok {
		ty = p.Elem().Underlying()
	}
	switch u := ty.(type) {
	case *types.Slice:
		return holdsMemory(u.Elem(), map[types.Type]bool{})
	case *types.Array:
		return holdsMemory(u.Elem(), map[types.Type]bool{})
	case *types.Map:
		return holdsMemory(u.Key(), map[types.Type]bool{}) || holdsMemory(u.Elem(), map[types.Type]bool{})
	case *types.Basic:
		return false
	}
	return true
}

// stdKeepsNone tells if fn, a function of the standard library, keeps no argument.
func (t *translator) stdKeepsNone(fn *types.Func) bool {
	keeps, _ := t.stdKeeps(fn)
	return !keeps
}

// getsMemory tells if a value of type ty is or holds a function with a parameter that
// can have memory.
func getsMemory(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		if isTypeParam(ty) {
			found = true
		} else if sig, ok := ty.Underlying().(*types.Signature); ok {
			for i := range sig.Params().Len() {
				found = found || holdsMemory(sig.Params().At(i).Type(), map[types.Type]bool{})
			}
		}
	})
	return found
}

// checkUnseenMemory rejects a panic in fd with the memory of a package-level variable, and a
// call that gives it to a function value that go2lean does not know. For a function value that is a parameter
// of fd, the callers decide, if go2lean translates each of them.
func (t *translator) checkUnseenMemory(fd *ast.FuncDecl) {
	fn := t.funcObj(fd)
	if fd.Body == nil || docHas(fd.Doc, "//lean:trusted") || !t.runsUnseen(fn) {
		return
	}
	var at []ast.Node
	b := t.newCodeBody(fn, fd.Type, fd.Body)
	b.handed(t.isConstVar, true, func(n ast.Node, u codeUse) {
		if u.panics && !slices.Contains(at, n) {
			at = append(at, n)
			const what = "a call that can panic with the memory of a package-level variable"
			t.unsupportedFix(n, what,
				what+": a //lean:trusted function, or code that go2lean does not translate, can recover the value and write it, and the model has the variable as a constant (issue #1363)",
				"Panic with a copy, such as slices.Clone(table), or with a string or an error that holds no memory of the variable.")
		}
		if (u.open || u.trusted || (u.openType || len(u.params) > 0) && t.unseenCallers(fn)) && !slices.Contains(at, n) {
			at = append(at, n)
			const what = "a call that gives the memory of a package-level variable to a function value that go2lean does not see"
			t.unsupportedFix(n, what,
				what+": a //lean:trusted function, or a caller that go2lean does not translate, can give a function that writes it, and the model has the variable as a constant (issue #1351)",
				"Give the function value a copy, such as slices.Clone(table), or the elements that it needs.")
		}
	})
}

// unseenCallers tells if code that go2lean does not translate can call fn: it is exported,
// an interface can have it, or a //lean:trusted function, code that can be left out of the
// model, or the first value of a package-level variable names it (var h = each).
func (t *translator) unseenCallers(fn *types.Func) bool {
	if t.unseenNames == nil {
		t.unseenNames = map[types.Object]bool{}
		for _, d := range t.scope.decls {
			fd, ok := d.node.(*ast.FuncDecl)
			_, isVar := d.obj.(*types.Var)
			if !(ok && docHas(fd.Doc, "//lean:trusted")) && !isVar && !t.scope.skippable(d.obj) {
				continue
			}
			ast.Inspect(d.node, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok {
					if f, ok := t.info.Uses[id].(*types.Func); ok {
						t.unseenNames[f.Origin()] = true
					}
				}
				return true
			})
		}
	}
	return fn.Exported() || t.unseenNames[fn] || fn.Type().(*types.Signature).Recv() != nil && t.interfaceMethod(fn.Name())
}

// Function values that panic with memory (issue #1374).
//
// A //lean:trusted function can run a function value, recover the value of its panic, and
// write the memory. The model gives a function value a copy of the variables around it, so
// it does not have the write. So a literal must not panic with the memory of a variable that
// it captures, nor a method value with that of its receiver. A function value must not panic
// with the memory of an argument either: a literal can call it with a captured variable
// (func() { f(b) }), and there f is not known.

// checkLitPanic rejects a panic in lit, or in a function that it calls, with the memory of
// the variables from. An error has no memory in the model that another name shares.
func (t *translator) checkLitPanic(lit *ast.FuncLit, from func(*types.Var) bool) {
	b := t.newCodeBody(nil, lit.Type, lit.Body)
	b.handed(func(v *types.Var) bool { return from(v) && !isError(v.Type()) }, false, func(n ast.Node, u codeUse) {
		// A literal in lit has its own check, which can find the same panic.
		if at := t.fset.Position(n.Pos()); u.panics && !slices.ContainsFunc(t.errs, func(e *Error) bool { return e.Pos == at && e.Name == panicValue }) {
			t.valuePanic(n, "a function literal that can panic with the memory of an argument, or of a variable of the code around it")
		}
	})
}

// panicsWithArg tells if fn can panic with the memory of an argument or of its receiver. An
// error is no such argument, as in checkLitPanic.
func (t *translator) panicsWithArg(fn *types.Func) bool {
	if r := t.codeRunOf(fn); r != nil {
		for i, u := range r.gets {
			if u.panics && (i < 0 || !isError(fn.Type().(*types.Signature).Params().At(i).Type())) {
				return true
			}
		}
	}
	return false
}

const panicValue = "a function value that can panic with memory that it did not make"

func (t *translator) valuePanic(at ast.Node, what string) string {
	return t.unsupportedFix(at, panicValue,
		what+": a //lean:trusted function that runs the function value can recover the memory and write it, and the model gives the function a copy (issue #1374)",
		"Panic with a copy, such as slices.Clone(b), or with a string or an error that holds no memory of the variable.")
}
