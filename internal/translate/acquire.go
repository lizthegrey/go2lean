package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// Functions that acquire, and what their callers keep (issues #1183 and #1556).
//
// After a Lock, a Load of an atomic or a receive from a channel, a goroutine sees what another
// one wrote before its Unlock, Store or send. That is no data race, so memory that a function
// can reach can change in such a call. For s.mu.Lock() go2lean takes the mutex to guard *s, and
// makes *s new. It does not know what another mutex guards, or what the other side of a channel
// writes: lockGuard rejects a Lock of such a mutex in a function that can reach shared memory.
// The same holds for the callers of the function with the Lock. So acquires finds each function
// that can acquire something like that, itself or in a function that it calls, and
// checkAcquires rejects a call of one in a function that can reach shared memory.
//
// In a //lean:trusted function a channel, a sync.WaitGroup, a sync.Once and a sync.Cond count
// too, and in a function that it calls if they come from outside of that function. What the
// body makes itself does not: then the other goroutine is its own.
//
// The library can call such a function too, if the program registered it: log.Print calls the
// Write that log.SetOutput got (issue #1640). checkAcquires rejects a function that can run
// such code, as checkRegistered does.
//
// What a trusted function takes out of a package-level variable, itself or in a function that it
// calls, is in canWait (unseenwait.go). docs/subset.md says what go2lean does not see: a wait in
// a function of the library.

// checkAcquires rejects the uses of functions that acquire in the function, if it has a
// parameter that can reach shared memory.
func (f *funcCtx) checkAcquires() {
	t := f.t
	var param *types.Var
	for _, p := range allParams(f.sig) {
		if reachesData(p.Type()) {
			param = p
			break
		}
	}
	if param == nil || f.fd.Body == nil {
		return
	}
	self := t.funcObj(f.fd)
	if u := t.stateUses[self]; u != nil {
		for _, r := range t.registered {
			if r.lib&u.runs != 0 && r.acquires {
				what := "the function " + f.fd.Name.Name + " can run code that the program registers in the standard library, and this code can acquire a mutex or an atomic, or wait for another goroutine"
				t.unsupportedFix(f.fd, what,
					"the function "+f.fd.Name.Name+" has the parameter "+param.Name()+", which can reach shared memory, and it can run code that the program registers in the standard library ("+r.at+"), which can acquire a mutex or an atomic, or wait for another goroutine: another goroutine can change that memory during the call, with no data race, and the model of the call keeps it (issue #1640)",
					"Register code that acquires nothing that the program has, or read the shared memory in a function that does not call the library.")
				return
			}
		}
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		for _, fn := range t.calledBy(n) {
			if fn != self && t.acquires(fn) {
				what := "a use of the function " + fn.Name() + ", which can acquire a mutex or an atomic, or wait for another goroutine"
				if why := t.canWait(fn); why != "" {
					what += " (" + why + ")"
				} else if fn.Pkg() == t.pkg {
					if g := t.otherWaitIn(t.declOf(fn)); g != nil {
						what += " (" + fn.Name() + " uses " + g.Name() + " of " + g.Pkg().Path() + ", which is in another module and can wait)"
					}
				}
				t.unsupportedFix(n, what,
					what+", in a function with the parameter "+param.Name()+", which can reach shared memory: another goroutine can change that memory during the call, with no data race, and the model of the call keeps it (issue #1556)",
					"Put the mutex or the atomic in the struct that it guards, or read the shared memory in a function that does not make this call.")
				return false
			}
		}
		return true
	})
}

// calledBy gives the functions of the program that the node n names, or that the library calls
// for it: Less in sort.Sort(x).
func (t *translator) calledBy(n ast.Node) []*types.Func {
	switch n := n.(type) {
	case *ast.CallExpr:
		return t.libraryCallees(n)
	case *ast.Ident:
		fn, ok := t.info.Uses[n].(*types.Func)
		if !ok {
			return nil
		}
		if recv := fn.Type().(*types.Signature).Recv(); recv != nil && types.IsInterface(recv.Type()) {
			return t.namedMethods(fn.Name())
		}
		if fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
			return []*types.Func{fn.Origin()}
		}
	}
	return nil
}

// libraryCallees gives the methods of the program that the library calls in the call c, because
// an argument has them. If the argument is an interface, these are the methods of the
// interface, and those that the library asks a value for (libraryCalls).
func (t *translator) libraryCallees(c *ast.CallExpr) (out []*types.Func) {
	fn := t.callee(c)
	if tv := t.info.Types[c.Fun]; tv.IsType() || tv.IsBuiltin() || fn == nil || fn.Pkg() == t.pkg || !t.takesInterface(c) {
		return nil
	}
	for _, a := range recvArgs(t, c) {
		ty := t.typeOf(a)
		if ty == nil || isNil(t.info, a) {
			continue
		}
		t.dynMethods(ty, func(m *types.Func) { out = append(out, m) })
		if i, ok := ty.Underlying().(*types.Interface); ok {
			names := maps.Clone(libraryCalls)
			for _, name := range []string{"Len", "Less", "Swap", "Read", "Write", "Set", "Lock", "Unlock"} {
				delete(names, name) // only through an interface that has them
			}
			for m := range i.Methods() {
				names[m.Name()] = true
			}
			for _, name := range slices.Sorted(maps.Keys(names)) { // the error names the first one
				out = append(out, t.namedMethods(name)...)
			}
		}
	}
	return out
}

// acquires tells if the function fn of the program can acquire something and go2lean does not
// know which memory that makes visible.
func (t *translator) acquires(fn *types.Func) bool {
	fn = fn.Origin()
	if fn.Pkg() != t.pkg {
		facts := t.depFactsOf(fn.Pkg()).acquires
		does, known := facts[funcKey(fn)]
		return does || !known
	}
	if t.acquiring == nil {
		t.canWait(fn)
		t.acquiresGiven(fn)
		t.acquiring = map[*types.Func]bool{}
		calls := map[*types.Func][]*types.Func{}
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if fd.Body == nil {
				return // assembly: see docs/trust.md
			}
			t.acquiring[fn] = t.acquiresHere(fd, false, false) >= fromCaller
			if docHas(fd.Doc, "//lean:trusted") {
				t.acquiring[fn] = t.acquiring[fn] || t.canWait(fn) != "" || t.acquiresGiven(fn) >= fromCaller
			}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				if n != nil && t.waitsElsewhere(fn, n) != nil {
					t.acquiring[fn] = true
				}
				for _, g := range t.calledBy(n) {
					if g.Pkg() == t.pkg {
						calls[fn] = append(calls[fn], g)
					} else if t.acquires(g) {
						t.acquiring[fn] = true
					}
				}
				return true
			})
		})
		for changed := true; changed; {
			changed = false
			for fn, gs := range calls {
				if !t.acquiring[fn] && slices.ContainsFunc(gs, func(g *types.Func) bool { return t.acquiring[g] }) {
					t.acquiring[fn], changed = true, true
				}
			}
		}
	}
	return t.acquiring[fn]
}

// litAcquires is acquiresHere for a function literal.
func (t *translator) litAcquires(lit *ast.FuncLit) bool {
	return t.acquiresHere(t.litCode([]*ast.FuncLit{lit}), false, false) >= fromCaller
}

// anyAcquires tells if some function or function literal of the package acquires something,
// itself or in a function of the package that it calls.
func (t *translator) anyAcquires() (found bool) {
	t.eachFunc(func(_ *ast.FuncDecl, fn *types.Func) { found = found || t.acquires(fn) })
	t.eachLit(func(lit *ast.FuncLit) { found = found || t.litAcquires(lit) })
	return found
}

// What a function can acquire that it did not make itself.
type acquireFrom int

const (
	ownOnly    acquireFrom = iota // nothing
	guarded                       // a lock in a struct in a parameter: the struct is new after the call
	fromCaller                    // something in a parameter
	fromOther                     // something else, or go2lean does not see where it comes from
)

// acquiresHere is acquires for the body of fd itself. With given, what the caller gives counts
// as in a trusted function. With waits, a lock of the package's own does not count (otherwait.go).
func (t *translator) acquiresHere(fd *ast.FuncDecl, given, waits bool) (from acquireFrom) {
	b := t.newBodyFlow(fd)
	b.fresh, b.otherCode = map[*types.Var]uint8{}, waits
	trusted := given || docHas(fd.Doc, "//lean:trusted")
	params := allParams(t.funcObj(fd).Type().(*types.Signature))
	// foreign tells if other code can have the mutex, the channel or the like that e is.
	foreign := func(e ast.Expr, guards bool) bool {
		v := rootOf(t.info, e)
		switch {
		case v == nil || isGlobalVar(v):
			return true
		case slices.Contains(params, v):
			if place, _ := t.guardedStruct(e); guards && place != nil {
				from = max(from, guarded)
				return false // the struct is new after the call: bodyFlow takes a Lock or a Load for a write
			}
			// The translated code has no channel, so a parameter is one of a trusted function.
			_, whole := ast.Unparen(e).(*ast.Ident)
			return !whole || given || trusted && !isChan(v.Type())
		}
		if isChan(t.typeOf(e)) {
			return !b.isFresh(v) && !isChan(v.Type()) && !(waits && b.fromOwnCalls(v))
		}
		// A pointer or a sync.Locker can be another name for a shared mutex.
		_, value := t.typeOf(e).Underlying().(*types.Struct)
		return (!value || t.sharedPlace(e)) && !b.isFresh(v)
	}
	mark := func(e ast.Expr, found bool) {
		if !found {
			return
		}
		if c, ok := ast.Unparen(e).(*ast.CallExpr); ok { // ctx.Done()
			if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
				e = sel.X
			}
		}
		if v := rootOf(t.info, e); v != nil && slices.Contains(params, v) {
			from = max(from, fromCaller)
		} else {
			from = fromOther
		}
	}
	if waits && t.takesWait(fd) {
		from = fromOther
	}
	called := map[ast.Node]bool{}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		e, ok := n.(ast.Expr)
		if !ok {
			return true
		}
		if c, ok := e.(*ast.CallExpr); ok {
			if _, unknown := t.acquireHavoc(c); unknown && !trusted {
				from = fromOther
			}
			m, guards := t.acquired(c)
			if m != nil && !(waits && t.ownLock(fd, t.callee(c), m, params)) && foreign(m, guards) {
				v := rootOf(t.info, m)
				mark(m, trusted || !guards || v == nil || isGlobalVar(v))
			}
			called[ast.Unparen(c.Fun)] = m != nil
		}
		if sel, ok := e.(*ast.SelectorExpr); ok && !called[sel] {
			// f := m.Lock, or (*sync.Mutex).Lock
			if fn, ok := t.info.Uses[sel.Sel].(*types.Func); ok {
				if does, _ := t.acquireMethod(fn); does && !(waits && t.ownLock(fd, fn, sel.X, params)) {
					s := t.info.Selections[sel]
					mark(sel.X, s == nil || s.Kind() != types.MethodVal || foreign(sel.X, false))
				}
			}
		}
		if tv := t.info.Types[e]; tv.IsValue() && isChan(tv.Type) {
			switch x := e.(type) {
			case *ast.CallExpr:
				fn := t.callee(x)
				own := isBuiltinCall(t.info, x, "make") || t.info.Types[x.Fun].IsType() ||
					fn != nil && fn.Pkg() != nil && (fn.Pkg().Path() == "time" || fn.Pkg() == t.pkg || t.isDep(fn.Pkg()))
				mark(e, !own)
			case *ast.ParenExpr:
			case *ast.SelectorExpr:
				if path, _, _ := sysNamed(t.typeOf(x.X)); path != "time" { // the C of a time.Timer
					mark(e, foreign(e, false))
				}
			default:
				mark(e, foreign(e, false))
			}
		}
		return true
	})
	return from
}

// readsOther tells if n is a call that acquires a mutex or the like that another goroutine can
// have: what that goroutine wrote is an input.
func (b *bodyFlow) readsOther(n ast.Node) bool {
	c, ok := n.(*ast.CallExpr)
	if !ok {
		return false
	}
	m, _ := b.t.acquired(c)
	if m == nil {
		return false
	}
	v := rootOf(b.t.info, m)
	return v == nil || isGlobalVar(v) || (b.t.isPointer(m) || b.t.sharedPlace(m)) && !b.isFresh(v)
}

// rootOf gives the variable that the place e starts from, or nil.
func rootOf(info *types.Info, e ast.Expr) *types.Var {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			v, _ := info.ObjectOf(x).(*types.Var)
			return v
		case *ast.SelectorExpr:
			if info.Selections[x] == nil {
				v, _ := info.Uses[x.Sel].(*types.Var)
				return v
			}
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		case *ast.UnaryExpr:
			if x.Op != token.AND {
				return nil
			}
			e = x.X
		default:
			return nil
		}
	}
}

// acquired gives the mutex, the atomic or the like that the call c of a function of the library
// acquires, or nil. guards tells if go2lean takes it to guard the struct that holds it.
func (t *translator) acquired(c *ast.CallExpr) (m ast.Expr, guards bool) {
	if t.pools != nil && t.pools.acquires[c] != nil {
		return t.pools.acquires[c], false // rewritePools replaced the Get
	}
	fn := t.callee(c)
	if fn == nil {
		return nil, false
	}
	does, guards := t.acquireMethod(fn)
	if !does {
		return nil, false
	}
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil && t.info.Selections[sel].Kind() == types.MethodVal {
		return sel.X, guards
	}
	if len(c.Args) > 0 {
		// atomic.LoadInt32(&x), or (*sync.Mutex).Lock(&mu)
		if u, ok := ast.Unparen(c.Args[0]).(*ast.UnaryExpr); ok && u.Op == token.AND {
			return u.X, guards
		}
		return c.Args[0], guards
	}
	return nil, false
}

// acquireFunc tells if the function fn of the library acquires its receiver or its first
// argument, or waits for it, and if go2lean takes that to guard the struct that holds it.
func acquireFunc(fn *types.Func) (does, guards bool) {
	recv := fn.Type().(*types.Signature).Recv()
	switch pathOf(fn) {
	case "sync":
		if recv == nil {
			return false, false
		}
		switch _, name, _ := sysNamed(recv.Type()); name {
		case "Mutex", "RWMutex", "Locker":
			return fn.Name() != "RLocker" && !strings.HasSuffix(fn.Name(), "Unlock"), true
		case "Map":
			return !slices.Contains([]string{"Store", "Delete", "Clear"}, fn.Name()), true
		case "Once":
			return true, true
		case "WaitGroup", "Cond":
			return fn.Name() == "Wait", false
		case "Pool":
			return fn.Name() == "Get", false
		}
	case "context":
		return fn.Name() == "Err" || fn.Name() == "Cause", false
	case "io":
		_, name, _ := sysNamed(typeOfRecv(fn))
		return name == "PipeReader" && fn.Name() == "Read" || name == "PipeWriter" && fn.Name() == "Write", false
	case "sync/atomic":
		return !strings.HasPrefix(fn.Name(), "Store"), true
	case "golang.org/x/sync/errgroup":
		return fn.Name() == "Wait", false
	}
	return false, false
}

func pathOf(fn *types.Func) string {
	if fn.Pkg() == nil {
		return ""
	}
	return fn.Pkg().Path()
}
