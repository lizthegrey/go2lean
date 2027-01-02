package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// What a //lean:trusted body does after it returns (issue #906). The model of a
// call has no effect after the return, so a goroutine that can still run then
// must write nothing that the translated code sees: not the memory of a
// parameter (usedLater), not the state (checkTrustedLate) and not the memory
// of a result (lateLocals). A goroutine is no problem if go2lean sees that the
// body waits for it (joined).

// findLate finds the code of the body that can run after the function
// returns: a go statement that the body does not wait for, and a function or a
// value that the body gives to the library, which can call it later (runsLater).
func (b *bodyFlow) findLate() {
	if b.fd.Body == nil {
		return
	}
	if b.namesLate() {
		b.late = append(b.late, lateCode{from: b.fd.Body.Pos(), to: b.fd.Body.End()})
	}
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		b.findHooks(n)
		switch n := n.(type) {
		case *ast.GoStmt:
			if b.joined(n, n.Call) {
				b.waited = append(b.waited, n)
			} else {
				b.late = append(b.late, lateCode{from: n.Pos(), to: n.End()})
			}
		case *ast.AssignStmt:
			if slices.ContainsFunc(n.Lhs, b.outsidePlace) {
				own := !slices.ContainsFunc(n.Lhs, b.ofLibrary)
				b.late = append(b.late, lateCode{from: n.Pos(), to: n.End(), store: true, own: own}) // http.DefaultTransport = x
			}
		case *ast.CallExpr:
			if fn := b.t.callee(n); b.runsLate(fn) {
				if b.joined(n, n) {
					b.waited = append(b.waited, n)
				} else {
					b.late = append(b.late, lateCode{from: n.Pos(), to: n.End()})
				}
			}
		}
		return true
	})
}

// canRunLate tells if a function value that the body keeps somewhere can run after the return:
// the body has late code, or it uses a function of the program that has some, and that can get
// a value with a function in it (w := &W{f}; w.Go()).
func (b *bodyFlow) canRunLate() bool {
	if len(b.late) > 0 {
		return true
	}
	if b.givesLate == 0 {
		b.givesLate = 1
		t := b.t
		t.findLateFuncs()
		plain := map[*ast.Ident]bool{} // the functions of calls that get no function
		ast.Inspect(b.fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				tv := t.info.Types[n.Fun]
				if tv.IsType() || tv.IsBuiltin() {
					break
				}
				args := recvArgs(t, n)
				if t.callee(n) == nil {
					args = n.Args // the X of X.f(…) for a field f is no argument
				}
				gives := slices.ContainsFunc(args, func(a ast.Expr) bool {
					ty := t.typeOf(a)
					return holdsCode(ty) || t.holdsInterface(ty)
				})
				fn := t.callee(n)
				switch {
				case fn == nil:
					if gives && !b.ownFunc(n.Fun, map[*types.Var]bool{}) && t.anyLate() {
						b.givesLate = 2
					}
				case !gives:
					if id := identOf(ast.Unparen(n.Fun)); id != nil {
						plain[id] = true
					}
				}
				// A function that go2lean does not know can get the value there: call(run, w).
				if gives && slices.ContainsFunc(args, func(a ast.Expr) bool {
					return takesFunc(t.typeOf(a)) && !b.ownFunc(a, map[*types.Var]bool{})
				}) && t.anyLate() {
					b.givesLate = 2
				}
				if slices.ContainsFunc(t.libraryLate(n), t.runsLateFunc) {
					b.givesLate = 2
				}
			case *ast.Ident:
				if !plain[n] && slices.ContainsFunc(t.funcsOf(n), t.runsLateFunc) {
					b.givesLate = 2
				}
			}
			return true
		})
	}
	return b.givesLate == 2
}

// startsLate tells if the body has late code, for the functions that call it: an assignment to a
// field of a type of the program is none (h.F = f), since no library has the value.
func (b *bodyFlow) startsLate() bool {
	return slices.ContainsFunc(b.late, func(l lateCode) bool { return !l.own })
}

// ofLibrary tells if the place e is in a variable or in a value of a type of the standard
// library or of another module.
func (b *bodyFlow) ofLibrary(e ast.Expr) (found bool) {
	t := b.t
	ast.Inspect(e, func(n ast.Node) bool {
		x, ok := n.(ast.Expr)
		if !ok || found {
			return !found
		}
		ty := t.typeOf(x)
		if ty == nil {
			return true
		}
		if p, ok := ty.Underlying().(*types.Pointer); ok {
			ty = p.Elem()
		}
		outside := func(p *types.Package) bool { return p != nil && p != t.pkg && !t.isDep(p) }
		if n, ok := types.Unalias(ty).(*types.Named); ok && outside(n.Obj().Pkg()) {
			found = true
		}
		if id, ok := x.(*ast.Ident); ok {
			if v, ok := t.info.Uses[id].(*types.Var); ok && isGlobalVar(v) && outside(v.Pkg()) {
				found = true
			}
		}
		return true
	})
	return found
}

// anyLate tells if some function of the program has late code, also a literal in a package-level
// variable.
func (t *translator) anyLate() bool {
	t.findLateFuncs()
	for _, late := range t.lateFuncs {
		if late {
			return true
		}
	}
	if fd := t.varCode(); fd != nil && t.newBodyFlow(fd).startsLate() {
		return true
	}
	return slices.ContainsFunc(t.programImports(), func(p *types.Package) bool {
		if !t.isDep(p) {
			return false
		}
		late, known := t.depFactsOf(p).lateFuncs[""]
		return late || !known
	})
}

// takesFunc tells if a value of type ty can have a function in it with a parameter that can hold
// a function.
func takesFunc(ty types.Type) (takes bool) {
	if ty == nil {
		return false
	}
	typesIn(ty, func(ty types.Type) {
		if sig, ok := ty.Underlying().(*types.Signature); ok {
			for v := range sig.Params().Variables() {
				takes = takes || holdsCode(v.Type())
			}
		}
	})
	return takes
}

// ownFunc tells if go2lean sees in the body each function that the value e can be or can have
// in it: a literal, or a function by its name, which canRunLate looks at. A parameter, a
// package-level variable and the result of a call can have any function of the program.
func (b *bodyFlow) ownFunc(e ast.Expr, seen map[*types.Var]bool) bool {
	t := b.t
	if ty := t.typeOf(e); ty != nil && !holdsCode(ty) && !t.holdsInterface(ty) || isNil(t.info, e) {
		return true
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.FuncLit:
		return true
	case *ast.Ident:
		v, ok := t.info.Uses[x].(*types.Var)
		if !ok {
			return true // the name of a function
		}
		if seen[v] {
			return true // the assignment that is on the way answers for it
		}
		seen[v] = true
		vals, all := b.valuesOf(v)
		return all && !b.canGetFunc(v) && !slices.ContainsFunc(vals, func(e ast.Expr) bool { return !b.ownFunc(e, seen) })
	case *ast.SelectorExpr:
		if s := t.info.Selections[x]; s != nil && s.Kind() != types.MethodExpr {
			return b.ownFunc(x.X, seen) // the receiver of a method value can have a function too
		}
		_, isFunc := t.info.Uses[x.Sel].(*types.Func)
		return isFunc
	case *ast.IndexExpr:
		return t.info.Types[x.Index].IsType() || b.ownFunc(x.X, seen)
	case *ast.IndexListExpr:
		return true // a generic function
	case *ast.StarExpr:
		return b.ownFunc(x.X, seen)
	case *ast.UnaryExpr:
		return x.Op == token.AND && b.ownFunc(x.X, seen)
	case *ast.CompositeLit:
		return !slices.ContainsFunc(x.Elts, func(el ast.Expr) bool {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			return !b.ownFunc(el, seen)
		})
	case *ast.CallExpr:
		return t.info.Types[x.Fun].IsType() && len(x.Args) == 1 && b.ownFunc(x.Args[0], seen)
	}
	return false
}

// canGetFunc tells if the local variable v can get a function in another way than by the values that
// valuesOf gives: each use of v that is not one of a few that only read it counts, such as an
// assignment to a part of it (r.run = f), its address, and a copy that shares memory with it.
func (b *bodyFlow) canGetFunc(v *types.Var) (can bool) {
	t := b.t
	var stack []ast.Node
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		if id, ok := n.(*ast.Ident); !ok || t.info.Uses[id] != v {
			return true
		}
		place, parent := t.wholePlace(stack)
		ty := t.typeOf(place)
		if ty != nil && !holdsCode(ty) && !t.holdsInterface(ty) {
			return true // a part with no function
		}
		if ty == nil || parent == nil {
			can = true
			return true
		}
		switch p := parent.(type) {
		case *ast.CallExpr:
			if p.Fun == place {
				return true // v.f(x)
			}
		case *ast.AssignStmt:
			if slices.Contains(p.Lhs, place) {
				can = can || place != ast.Expr(n.(*ast.Ident)) // valuesOf has v = x
				return true
			}
		case *ast.RangeStmt:
			can = can || p.Key == place || p.Value == place
		case *ast.UnaryExpr:
			can = can || p.Op == token.AND
		case *ast.SliceExpr:
			can = true // of an array
		case *ast.SelectorExpr:
			// A method with a pointer receiver gets the address.
			m, ok := t.info.Uses[p.Sel].(*types.Func)
			can = can || !ok || t.isPointerMethod(m)
		}
		can = can || t.sharesFunc(ty)
		return true
	})
	return can
}

func (t *translator) isPointerMethod(m *types.Func) bool {
	r := m.Type().(*types.Signature).Recv()
	if r == nil {
		return false
	}
	_, ok := r.Type().Underlying().(*types.Pointer)
	return ok
}

// sharesFunc tells if a copy of a value of the type shares memory with it that can hold a function.
func (t *translator) sharesFunc(ty types.Type) (shares bool) {
	typesIn(ty, func(ty types.Type) {
		switch ty.Underlying().(type) {
		case *types.Pointer, *types.Slice, *types.Map, *types.Chan:
			shares = shares || holdsCode(ty) || t.holdsInterface(ty)
		case *types.Interface:
			shares = true
		}
	})
	return shares
}

// libraryLate gives the methods of the program that the library calls in the call c, or none
// if c calls a function of the program.
func (t *translator) libraryLate(c *ast.CallExpr) []*types.Func {
	if fn := t.callee(c); fn == nil || fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
		return nil
	} else if isSender(fn) {
		return t.senderMethods()
	}
	return t.argMethods(c)
}

// findLateFuncs finds the functions of the package that have late code, themselves or in a
// function that they call.
func (t *translator) findLateFuncs() {
	if t.lateFuncs == nil {
		t.lateFuncs = map[*types.Func]bool{}
		t.findingLate = true
		defer func() { t.findingLate = false }()
		calls := map[*types.Func][]*types.Func{}
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if fd.Body == nil {
				return
			}
			t.lateFuncs[fn] = t.newBodyFlow(fd).startsLate()
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				var gs []*types.Func
				switch n := n.(type) {
				case *ast.Ident:
					gs = t.funcsOf(n)
				case *ast.CallExpr:
					gs = t.libraryLate(n)
				}
				for _, g := range gs {
					if g.Pkg() == t.pkg {
						calls[fn] = append(calls[fn], g)
					} else if t.runsLateFunc(g) {
						t.lateFuncs[fn] = true
					}
				}
				return true
			})
		})
		for changed := true; changed; {
			changed = false
			for fn, gs := range calls {
				if !t.lateFuncs[fn] && slices.ContainsFunc(gs, func(g *types.Func) bool { return t.lateFuncs[g] }) {
					t.lateFuncs[fn], changed = true, true
				}
			}
		}
	}
}

// isLate is runsLateFunc for code that did not call findLateFuncs.
func (t *translator) isLate(fn *types.Func) bool {
	t.findLateFuncs()
	return t.runsLateFunc(fn)
}

// runsLateFunc tells if the function fn of the program has late code (findLateFuncs).
func (t *translator) runsLateFunc(fn *types.Func) bool {
	if fn.Pkg() == t.pkg {
		return t.lateFuncs[fn]
	}
	late, known := t.depFactsOf(fn.Pkg()).lateFuncs[funcKey(fn)]
	return late || !known
}

// funcsOf gives the functions of the program that id can name: for a method of an interface,
// each method with its name.
func (t *translator) funcsOf(id *ast.Ident) []*types.Func {
	fn, ok := t.info.Uses[id].(*types.Func)
	if !ok {
		return nil
	}
	if recv := fn.Type().(*types.Signature).Recv(); recv != nil && types.IsInterface(recv.Type()) {
		return t.namedMethods(fn.Name())
	}
	if fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
		return []*types.Func{fn.Origin()}
	}
	return nil
}

// waitedWrites tells if a goroutine that the body waits for can write memory
// or state that is not its own. After a panic the body does not wait.
func (b *bodyFlow) waitedWrites() (writes bool) {
	for _, g := range b.waited {
		ast.Inspect(g, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				if fn := b.t.callee(n); fn == nil && !b.t.info.Types[n.Fun].IsBuiltin() && !b.t.info.Types[n.Fun].IsType() || fn != nil && (fn.Pkg() == b.t.pkg || b.t.isDep(fn.Pkg())) {
					_, isLit := ast.Unparen(n.Fun).(*ast.FuncLit)
					writes = writes || !isLit
				}
			case *ast.Ident:
				v, ok := b.t.info.Uses[n].(*types.Var)
				if !ok || v.IsField() || g.Pos() <= v.Pos() && v.Pos() < g.End() {
					return true
				}
				writes = writes || b.isTarget(n) || holdsVisible(v.Type()) && !isWaitGroup(v.Type()) && !isChan(v.Type()) && b.memory(n, flowState{})&usedWrite != 0
			}
			return true
		})
	}
	return writes
}

func isChan(ty types.Type) bool {
	_, ok := ty.Underlying().(*types.Chan)
	return ok
}

// recovers tells if the code after a panic in the body can run: the body calls
// recover, not in a goroutine of its own (see endsEarly), or its contract permits a panic.
// runtime.Goexit leaves the body without a wait too, and the rest of the program goes on.
func (b *bodyFlow) recovers() bool {
	found := docHas(b.fd.Doc, "//lean:may_panic") || docHas(b.fd.Doc, "//lean:on_panic")
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if _, ok := n.(*ast.GoStmt); ok {
			return false
		}
		if c, ok := n.(*ast.CallExpr); ok && isBuiltinCall(b.t.info, c, "recover") {
			found = true
		}
		return true
	})
	return found || b.exits(b.fd.Body)
}

// exits tells if the code in n uses runtime.Goexit.
func (b *bodyFlow) exits(n ast.Node) (found bool) {
	ast.Inspect(n, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			fn, ok := b.t.info.Uses[id].(*types.Func)
			found = found || ok && fn.FullName() == "runtime.Goexit"
		}
		return !found
	})
	return found
}

// endsEarly gives the functions of the program that a goroutine of the body calls which
// recovers from a panic: if one of them waits for its own goroutine, a panic can end it before
// the wait, and the body goes on. It tells too if the goroutine calls a function value, which
// can be each function.
func (b *bodyFlow) endsEarly() (calls []*types.Func, any bool) {
	t := b.t
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		g, ok := n.(*ast.GoStmt)
		if !ok {
			return true
		}
		recovers := false
		ast.Inspect(g, func(n ast.Node) bool {
			c, ok := n.(*ast.CallExpr)
			recovers = recovers || ok && isBuiltinCall(t.info, c, "recover")
			return !recovers
		})
		if !recovers {
			return true
		}
		ast.Inspect(g, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.Ident:
				if fn, ok := t.info.Uses[n].(*types.Func); ok {
					recv := fn.Type().(*types.Signature).Recv()
					if recv != nil && types.IsInterface(recv.Type()) {
						calls = append(calls, t.namedMethods(fn.Name())...) // Error of an error has no package
					} else if fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
						calls = append(calls, fn.Origin())
					}
				}
			case *ast.CallExpr:
				_, isLit := ast.Unparen(n.Fun).(*ast.FuncLit)
				tv := t.info.Types[n.Fun]
				any = any || t.callee(n) == nil && !isLit && !tv.IsBuiltin() && !tv.IsType()
				if !tv.IsType() {
					calls = append(calls, t.argMethods(n)...)
				}
			}
			return true
		})
		return true
	})
	return calls, any
}

// outsidePlace tells if the assignment target e can be a place of the standard
// library or of another module that can hold a function or an interface: its
// package can call the value later. It is a part of a package-level variable
// (http.DefaultClient.Transport), or it is behind a pointer that can have the
// address of one (c := http.DefaultClient; c.Transport = x).
func (b *bodyFlow) outsidePlace(e ast.Expr) bool {
	t := b.t
	outside := func(p *types.Package) bool { return p != nil && p != t.pkg && !t.isDep(p) }
	ty := t.typeOf(e)
	if ty == nil || !holdsCode(ty) && !t.holdsInterface(ty) {
		return false
	}
	owner, pointer := false, false
	for x := ast.Unparen(e); ; {
		if n, ok := types.Unalias(t.typeOf(x)).(*types.Named); ok && outside(n.Obj().Pkg()) {
			owner = true
		}
		if _, ok := t.typeOf(x).Underlying().(*types.Signature); ok {
			owner = true
		}
		switch y := x.(type) {
		case *ast.SelectorExpr:
			if v, ok := t.info.Uses[y.Sel].(*types.Var); ok && isGlobalVar(v) {
				return outside(v.Pkg())
			}
			if s := t.info.Selections[y]; s != nil && s.Indirect() {
				pointer = true
			}
			x = ast.Unparen(y.X)
		case *ast.StarExpr:
			pointer, x = true, ast.Unparen(y.X)
		case *ast.IndexExpr:
			pointer, x = true, ast.Unparen(y.X)
		case *ast.Ident:
			v, ok := t.info.ObjectOf(y).(*types.Var)
			if !ok {
				return false
			}
			if isGlobalVar(v) && outside(v.Pkg()) {
				return true // with a dot import
			}
			return pointer && owner && !b.isFresh(v)
		default:
			return pointer && owner // f().x = y
		}
	}
}

// joined tells if the function waits for the goroutine that n, a statement or
// the call of a Go method, starts: with a sync.WaitGroup or an
// errgroup.Group, or with a channel that the goroutine closes. It knows only
// the usual forms:
//
//	var w sync.WaitGroup; w.Add(1); go func() { defer w.Done(); … }(); w.Wait()
//	w.Go(func() { … }); w.Wait()
//	c := make(chan struct{}); go func() { defer close(c); … }(); <-c
//
// The variable is a local one with no other use, and the wait is a statement
// of the function body, after n and with no return between them.
func (b *bodyFlow) joined(n ast.Node, c *ast.CallExpr) bool {
	t := b.t
	if _, isGo := n.(*ast.GoStmt); !isGo {
		sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != "Go" {
			return false
		}
		v := b.localVar(sel.X)
		return v != nil && b.ownGroup(v) && b.groupUses(v, false) && b.waits(n, v)
	}
	lit, ok := ast.Unparen(c.Fun).(*ast.FuncLit)
	if !ok || len(lit.Body.List) == 0 {
		return false
	}
	d, ok := lit.Body.List[0].(*ast.DeferStmt)
	if !ok {
		return false
	}
	if isBuiltinCall(t.info, d.Call, "close") {
		v := b.localVar(d.Call.Args[0])
		if v == nil || len(b.uses[v]) != 2 || b.inLoop(n) || !b.madeChan(v) {
			return false
		}
		return b.waits(n, v)
	}
	sel, ok := d.Call.Fun.(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Done" || !isWaitGroup(t.typeOf(sel.X)) {
		return false
	}
	v := b.localVar(sel.X)
	return v != nil && b.ownGroup(v) && b.groupUses(v, true) && b.waits(n, v)
}

// ownGroup tells if no other code has the group v, if it is a sync.WaitGroup:
// v is not a pointer, or its declaration makes the group. Else the other code
// can call Done, and Wait returns too early.
func (b *bodyFlow) ownGroup(v *types.Var) (own bool) {
	if _, ok := v.Type().Underlying().(*types.Pointer); !ok || !isWaitGroup(v.Type()) {
		return true
	}
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if as, ok := n.(*ast.AssignStmt); ok && as.Tok == token.DEFINE && len(as.Lhs) == len(as.Rhs) {
			for i, l := range as.Lhs {
				own = own || b.isVar(l, v) && b.newValue(as.Rhs[i], v)
			}
		}
		return true
	})
	return own
}

func isWaitGroup(ty types.Type) bool {
	path, name, _ := sysNamed(ty)
	return path == "sync" && name == "WaitGroup"
}

// localVar gives the local variable that e is, or nil.
func (b *bodyFlow) localVar(e ast.Expr) *types.Var {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return nil
	}
	v, _ := b.t.info.Uses[id].(*types.Var)
	if v == nil || v.Pos() < b.fd.Body.Pos() || v.Pos() >= b.fd.Body.End() {
		return nil
	}
	return v
}

// madeChan tells if v is a channel that its declaration makes.
func (b *bodyFlow) madeChan(v *types.Var) (made bool) {
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if as, ok := n.(*ast.AssignStmt); ok && len(as.Lhs) == 1 && as.Tok == token.DEFINE && b.isVar(as.Lhs[0], v) {
			c, ok := as.Rhs[0].(*ast.CallExpr)
			made = ok && isBuiltinCall(b.t.info, c, "make")
		}
		return true
	})
	return made
}

// groupUses tells if each use of the group v is a call of Go or Wait, or with
// adds a call of Wait, of Done as the first deferred call of a goroutine, or
// of Add that countsGo knows, and if v is declared in the function body.
func (b *bodyFlow) groupUses(v *types.Var, adds bool) bool {
	adding, starts := 0, 0
	for _, id := range b.uses[v] {
		sel, ok := b.parent[id].(*ast.SelectorExpr)
		if !ok {
			return false
		}
		c, ok := b.parent[sel].(*ast.CallExpr)
		if !ok || c.Fun != sel {
			return false
		}
		switch sel.Sel.Name {
		case "Wait":
			if b.inLit(c) {
				return false
			}
		case "Go":
			if adds {
				return false
			}
		case "Done":
			d, ok := b.parent[c].(*ast.DeferStmt)
			if !ok || !adds {
				return false
			}
			body, _ := b.parent[d].(*ast.BlockStmt)
			lit, ok := b.parent[body].(*ast.FuncLit)
			if !ok || body.List[0] != d {
				return false
			}
			g, ok := b.parent[lit].(*ast.CallExpr)
			if _, isGo := b.parent[g].(*ast.GoStmt); !ok || !isGo || g.Fun != lit {
				return false
			}
			starts++
		case "Add":
			if !adds || !b.countsGo(c, v) {
				return false
			}
			adding++
		default:
			return false
		}
	}
	return !adds || adding == starts
}

// countsGo tells if the call c of v.Add adds 1 just before one go statement
// that calls v.Done, or adds the number of the passes of the loop just after
// it, where each pass starts one such goroutine.
func (b *bodyFlow) countsGo(c *ast.CallExpr, v *types.Var) bool {
	es, ok := b.parent[c].(*ast.ExprStmt)
	if !ok || b.inLit(es) {
		return false
	}
	next := b.next(es)
	if tv := b.t.info.Types[c.Args[0]]; tv.Value != nil {
		return tv.Value.ExactString() == "1" && b.startsDone(next, v)
	}
	r, ok := next.(*ast.RangeStmt)
	if !ok || hasCallOtherThanLen(b.t.info, c.Args[0]) {
		return false
	}
	n := types.ExprString(ast.Unparen(c.Args[0]))
	switch b.t.typeOf(r.X).Underlying().(type) {
	case *types.Slice: // not a map, which the loop can make longer
		n = types.ExprString(c.Args[0])
		if n != "len("+types.ExprString(r.X)+")" {
			return false
		}
	case *types.Basic:
		if isString(b.t.typeOf(r.X)) || n != types.ExprString(r.X) {
			return false
		}
	default:
		return false
	}
	// Each pass starts one goroutine, and no pass is left out.
	starts, all := 0, true
	for _, s := range r.Body.List {
		if b.startsDone(s, v) {
			starts++
			continue
		}
		ast.Inspect(s, func(n ast.Node) bool {
			switch n.(type) {
			case *ast.BranchStmt, *ast.ReturnStmt:
				all = false
			}
			return true
		})
	}
	return all && starts == 1
}

func hasCallOtherThanLen(info *types.Info, e ast.Expr) bool {
	if c, ok := ast.Unparen(e).(*ast.CallExpr); ok && isBuiltinCall(info, c, "len") {
		e = c.Args[0]
	}
	return hasCall(info, e)
}

// startsDone tells if s is go func() { defer v.Done(); … }().
func (b *bodyFlow) startsDone(s ast.Stmt, v *types.Var) bool {
	g, ok := s.(*ast.GoStmt)
	if !ok {
		return false
	}
	lit, ok := g.Call.Fun.(*ast.FuncLit)
	if !ok || len(lit.Body.List) == 0 {
		return false
	}
	d, ok := lit.Body.List[0].(*ast.DeferStmt)
	if !ok {
		return false
	}
	sel, ok := d.Call.Fun.(*ast.SelectorExpr)
	return ok && sel.Sel.Name == "Done" && b.isVar(sel.X, v)
}

// next gives the statement after s in its block, or nil.
func (b *bodyFlow) next(s ast.Stmt) ast.Stmt {
	block, ok := b.parent[s].(*ast.BlockStmt)
	if !ok {
		return nil
	}
	if i := slices.Index(block.List, s); i+1 < len(block.List) {
		return block.List[i+1]
	}
	return nil
}

func (b *bodyFlow) inLoop(n ast.Node) bool {
	for ; n != nil; n = b.parent[n] {
		switch n.(type) {
		case *ast.ForStmt, *ast.RangeStmt:
			return true
		}
	}
	return false
}

// waits tells if a statement of the function body after the one with n is
// v.Wait() or <-v, and nothing between them returns or jumps.
func (b *bodyFlow) waits(n ast.Node, v *types.Var) bool {
	if b.inLit(n) {
		return false
	}
	top := n
	for b.parent[top] != ast.Node(b.fd.Body) {
		if top = b.parent[top]; top == nil {
			return false
		}
		if _, ok := top.(*ast.DeferStmt); ok {
			return false // defer w.Go(f) starts the goroutine after the wait
		}
	}
	after := false
	for _, s := range b.fd.Body.List {
		if ast.Node(s) == top {
			after = true
		} else if after && b.isWait(s, v) {
			return true
		}
		if after {
			jumps := false
			ast.Inspect(s, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.FuncLit:
					return false
				case *ast.ReturnStmt:
					jumps = true
				case *ast.BranchStmt:
					jumps = jumps || n.Tok == token.GOTO
				}
				return true
			})
			if jumps {
				return false
			}
		}
	}
	return false
}

// isWait tells if the first thing that the statement s does is to wait for v:
// v.Wait(), <-v, err := v.Wait(), if err := v.Wait(); … or return v.Wait().
func (b *bodyFlow) isWait(s ast.Stmt, v *types.Var) bool {
	var e ast.Expr
	switch s := s.(type) {
	case *ast.ExprStmt:
		e = s.X
	case *ast.AssignStmt:
		if len(s.Rhs) != 1 {
			return false
		}
		e = s.Rhs[0]
	case *ast.ReturnStmt:
		return slices.ContainsFunc(s.Results, func(r ast.Expr) bool { return b.isWait(&ast.ExprStmt{X: r}, v) })
	case *ast.IfStmt:
		return s.Init != nil && b.isWait(s.Init, v)
	default:
		return false
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		return e.Op == token.ARROW && b.isVar(e.X, v)
	case *ast.CallExpr:
		sel, ok := e.Fun.(*ast.SelectorExpr)
		return ok && sel.Sel.Name == "Wait" && b.isVar(sel.X, v)
	}
	return false
}

// lateLocals tells if the late code of the body can write memory of a local
// variable that the caller can have too: in a result, or in a place that
// keeps it.
func (b *bodyFlow) lateLocals() bool {
	if !b.canRunLate() {
		return false
	}
	params := allParams(b.t.funcObj(b.fd).Type().(*types.Signature))
	for v, ids := range b.uses {
		if isGlobalVar(v) || v.IsField() || slices.Contains(params, v) || v.Pos() < b.fd.Pos() || v.Pos() >= b.fd.End() {
			continue // param and stateUse have these
		}
		if b.inHook(v) {
			continue // a value of the library
		}
		writes, given := false, b.results[v] && holdsVisible(v.Type())
		stored := false // the writes of a value that the body gives to the library
		for _, id := range ids {
			var use memUse
			if b.inStore(id) {
				stored = stored || b.memory(id, flowState{})&usedLater != 0
				continue
			}
			late := b.whenRuns(id) == runsLate
			if late && b.isTarget(id) {
				writes = true // the variable itself, whose address another name can have
			}
			if up, ok := b.parent[id].(*ast.SendStmt); ok && up.Chan == id {
				continue
			}
			if c, ok := b.parent[id].(*ast.CallExpr); ok && isBuiltinCall(b.t.info, c, "close") {
				continue
			}
			use = b.memory(id, flowState{})
			writes = writes || use&usedLater != 0
			given = given || use&(usedResult|usedHidden|usedKeep|opaqueResult) != 0
		}
		if stored && given || writes && (given || !b.declaredIn(v) && holdsVisible(v.Type()) && !b.isFresh(v)) {
			return true
		}
	}
	return false
}

// inStore tells if n is in an assignment of a value that the library can call
// later (outsidePlace).
func (b *bodyFlow) inStore(n ast.Node) bool {
	return slices.ContainsFunc(b.late, func(l lateCode) bool { return l.store && l.from <= n.Pos() && n.End() <= l.to })
}

// declaredIn tells if v is a variable of the late code itself.
func (b *bodyFlow) declaredIn(v *types.Var) bool {
	return slices.ContainsFunc(b.late, func(l lateCode) bool { return l.from <= v.Pos() && v.Pos() < l.to })
}

// isTarget tells if the code writes the variable id, or a part of it, there.
func (b *bodyFlow) isTarget(id *ast.Ident) bool {
	var e ast.Expr = id
	for {
		switch p := b.parent[e].(type) {
		case *ast.ParenExpr:
			e = p
		case *ast.SelectorExpr:
			e = p
		case *ast.IndexExpr:
			if p.X != e {
				return false
			}
			e = p
		case *ast.AssignStmt:
			return p.Tok != token.DEFINE && slices.Contains(p.Lhs, e)
		case *ast.IncDecStmt:
			return true
		case *ast.RangeStmt:
			return p.X != e && p.Tok == token.ASSIGN
		default:
			return false
		}
	}
}
