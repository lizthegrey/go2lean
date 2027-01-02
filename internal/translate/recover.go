package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"go/version"
	"maps"
	"slices"
	"strconv"
	"strings"
)

// recover, and the functions that go on after a panic.
//
// Go gives recover() a value that is not nil only in a function that a defer
// statement called directly, while the function with the defer panics. So the
// model of a function f that calls recover() has a first parameter, panicking,
// and recover() != nil is panicking = true. A plain call of f passes false.
//
// A function F that starts with defer f(&err) has this model (a deferred literal that
// calls recover is a function f too: closurelift.go):
//
//	match (← GoM.recovering (do the rest of F)) with
//	| some (n, err, dst) => the deferred call with false; return its results
//	| none => the deferred call with true; return the results of a panic
//
// GoM keeps no memory of a call that panics. So after a panic a result that
// F writes only in a return is zero, as in Go, and all else that F could have
// written is unknown (GoM.lost): a proof must hold for each value. In a
// function that reads an input or calls assembly (GoIO), so is the number of
// inputs read, and the unknown values depend on the world at the call.
//
// The model of a body can panic where Go does not (reslice.go, sortpanic.go,
// recursion.go). A proof of F does not exclude the panics that F recovers, so
// F has the same limits as a function with //lean:may_panic (toleratesPanic).

// panicking is the name of the first parameter of a function that calls
// recover, and of the function that a contract reads it with.
const panicking = "panicking"

// recoverCalls gives the calls of recover in n, but not those in a function
// literal, which is a function of its own.
func (t *translator) recoverCalls(n ast.Node) []*ast.CallExpr { return recoverCalls(t.info, n) }

func recoverCalls(info *types.Info, n ast.Node) []*ast.CallExpr {
	var out []*ast.CallExpr
	ast.Inspect(n, func(n ast.Node) bool {
		if _, ok := n.(*ast.FuncLit); ok {
			return false
		}
		if c, ok := n.(*ast.CallExpr); ok && isBuiltinCall(info, c, "recover") {
			out = append(out, c)
		}
		return true
	})
	return out
}

// recovers tells if fn, a function of the package, calls recover.
func (t *translator) recovers(fn *types.Func) bool {
	if fn == nil || fn.Pkg() != t.pkg {
		return false
	}
	fd := t.declOf(fn)
	return fd != nil && fd.Body != nil && len(t.recoverCalls(fd.Body)) > 0
}

// recoverNames gives the functions of the package that call recover, by
// funcKey, for the packages that use it (see depModel). The value tells if the
// model of the function has the parameter panicking.
func (t *translator) recoverNames() map[string]bool {
	out := map[string]bool{}
	for _, f := range t.files {
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil || len(t.recoverCalls(fd.Body)) == 0 {
				continue
			}
			if fn, ok := t.info.Defs[fd.Name].(*types.Func); ok {
				out[funcKey(fn)] = !docHas(fd.Doc, "//lean:trusted")
			}
		}
	}
	return out
}

// takesPanicking tells if the model of fn has the parameter panicking. A method
// has none: it calls recover only if it is //lean:trusted.
func (t *translator) takesPanicking(fn *types.Func) bool {
	if fn == nil || fn.Type().(*types.Signature).Recv() != nil {
		return false
	}
	if fn.Pkg() != nil && t.isDep(fn.Pkg()) {
		return t.depModelOf(fn).recovers[funcKey(fn)]
	}
	return t.recovers(fn) && !t.trustedFunc(fn)
}

// anyRecovers is recovers, also for a function of another package of the
// program. A call of an interface method can be a call of each method with its
// name.
func (t *translator) anyRecovers(fn *types.Func) bool {
	if fn == nil {
		return false
	}
	if r := fn.Type().(*types.Signature).Recv(); r != nil && types.IsInterface(r.Type()) {
		t.declGraph()
		for _, f := range t.files {
			for _, d := range f.Decls {
				if fd, ok := d.(*ast.FuncDecl); ok && fd.Recv != nil && fd.Name.Name == fn.Name() && fd.Body != nil && len(t.recoverCalls(fd.Body)) > 0 {
					return true
				}
			}
		}
		return false
	}
	if t.recovers(fn) {
		return true
	}
	if fn.Pkg() == nil || !t.isDep(fn.Pkg()) {
		return false
	}
	_, ok := t.depModelOf(fn).recovers[funcKey(fn)]
	return ok
}

// findRecover finds the call of recover in the body of a function that go2lean
// translates, and the variable that has its value. It gives an error for each
// call that the model does not have.
func (f *funcCtx) findRecover() {
	t := f.t
	calls := t.recoverCalls(f.fd.Body)
	if len(calls) == 0 {
		return
	}
	f.recoverCalls = calls
	if f.sig.Recv() != nil || f.sig.TypeParams().Len() > 0 || t.rec[t.funcObj(f.fd)] != nil {
		t.unsupportedFix(calls[0], "recover in a method, a generic function or a recursive function",
			"recover in a method, a generic function or a recursive function",
			"Call recover in a function that has no receiver and no type parameters, and defer that function.")
		return
	}
	first := t.firstRecover(f.fd.Body)
	for _, c := range calls {
		if c != first {
			t.unsupportedFix(c, "recover that is not the first thing that the function does",
				"recover that is not the first thing that the function does, or a second one (it can have a value only once, and a deferred function that does not get to it lets the panic go on)",
				"Start the function with r := recover(), if r := recover(); r != nil or if recover() != nil.")
			return
		}
	}
	f.recoverCall = first
	f.panicking = f.declare(nil, panicking, 0)
	// The value: only a comparison with nil.
	used := map[*ast.Ident]bool{}
	var value types.Object
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			if len(n.Rhs) == 1 && ast.Unparen(n.Rhs[0]) == ast.Expr(first) {
				id := n.Lhs[0].(*ast.Ident)
				if value = t.info.Defs[id]; value == nil && id.Name != "_" {
					t.unsupported(n, "a value of recover in a variable that is not new")
				}
			}
		case *ast.BinaryExpr:
			if n.Op == token.EQL || n.Op == token.NEQ {
				for _, p := range [][2]ast.Expr{{n.X, n.Y}, {n.Y, n.X}} {
					if id, ok := ast.Unparen(p[0]).(*ast.Ident); ok && isNil(t.info, p[1]) {
						used[id] = true
					}
				}
			}
		}
		return true
	})
	if value == nil {
		return
	}
	f.recoverValue = value
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && t.info.Uses[id] == value && !used[id] {
			t.unsupportedFix(id, "a use of the value of recover other than r == nil and r != nil",
				"a use of the value of recover other than r == nil and r != nil (the model does not know the value of a panic)",
				"Compare it with nil only.")
		}
		return true
	})
}

// firstRecover gives the call of recover that the body evaluates before all
// else, or nil: r := recover() or recover() as the first statement, or as the
// init of a first if, or the left operand of its condition.
func (t *translator) firstRecover(body *ast.BlockStmt) *ast.CallExpr {
	if len(body.List) == 0 {
		return nil
	}
	call := func(e ast.Expr) *ast.CallExpr {
		if c, ok := ast.Unparen(e).(*ast.CallExpr); ok && isBuiltinCall(t.info, c, "recover") {
			return c
		}
		return nil
	}
	simple := func(s ast.Stmt) *ast.CallExpr {
		switch s := s.(type) {
		case *ast.ExprStmt:
			return call(s.X)
		case *ast.AssignStmt:
			if len(s.Lhs) == 1 && len(s.Rhs) == 1 && isIdent(s.Lhs[0]) {
				return call(s.Rhs[0])
			}
		}
		return nil
	}
	s, ok := body.List[0].(*ast.IfStmt)
	if !ok {
		return simple(body.List[0])
	}
	if s.Init != nil {
		return simple(s.Init)
	}
	for e := s.Cond; ; {
		b, ok := ast.Unparen(e).(*ast.BinaryExpr)
		if !ok {
			return nil
		}
		if b.Op == token.EQL || b.Op == token.NEQ {
			if isNil(t.info, b.Y) {
				return call(b.X)
			}
			return nil
		}
		if b.Op != token.LAND && b.Op != token.LOR {
			return nil
		}
		e = b.X
	}
}

// isRecoverStmt tells if s is the statement of a call of recover: r :=
// recover(), _ = recover() or recover(). The model has the value as the
// parameter panicking, or findRecover gave an error.
func (f *funcCtx) isRecoverStmt(s ast.Stmt) bool {
	var e ast.Expr
	switch s := s.(type) {
	case *ast.ExprStmt:
		e = s.X
	case *ast.AssignStmt:
		if len(s.Rhs) == 1 {
			e = s.Rhs[0]
		}
	}
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	return ok && slices.Contains(f.recoverCalls, c)
}

// recoverTest translates r == nil, r != nil, recover() == nil and
// recover() != nil.
func (f *funcCtx) recoverTest(e *ast.BinaryExpr) (val, bool) {
	t := f.t
	if f.recoverCall == nil || e.Op != token.EQL && e.Op != token.NEQ {
		return val{}, false
	}
	for _, p := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
		x := ast.Unparen(p[0])
		id, isID := x.(*ast.Ident)
		if !isNil(t.info, p[1]) || x != ast.Expr(f.recoverCall) && !(isID && f.recoverValue != nil && t.info.Uses[id] == f.recoverValue) {
			continue
		}
		return val{s: "(" + f.panicking + " = " + strconv.FormatBool(e.Op == token.NEQ) + ")", prop: true}, true
	}
	return val{}, false
}

// recoverDefer gives the defer statement of a function that calls recover, in
// the body of fd, or nil.
func (t *translator) recoverDefer(fd *ast.FuncDecl) *ast.DeferStmt {
	if fd.Body == nil || docHas(fd.Doc, "//lean:trusted") {
		return nil
	}
	var found *ast.DeferStmt
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if _, ok := n.(*ast.FuncLit); ok {
			return false
		}
		if d, ok := n.(*ast.DeferStmt); ok && found == nil && t.anyRecovers(t.callee(d.Call)) {
			found = d
		}
		return true
	})
	return found
}

// toleratesPanic gives why a proof of fd does not exclude that the model
// panics, for an error message, or "": its contract permits a panic, or fd
// recovers from one.
func (t *translator) toleratesPanic(fd *ast.FuncDecl) string {
	if fd == nil || fd.Body == nil {
		return ""
	}
	for _, kind := range []string{"//lean:may_panic", "//lean:on_panic"} {
		if docHas(fd.Doc, kind) {
			return kind
		}
	}
	if t.recoverDefer(fd) != nil {
		return "a deferred recover"
	}
	return ""
}

// checkRecoverDefer gives an error for a function with a deferred recover that
// the model does not have, and tells if it has one that the model has.
func (f *funcCtx) checkRecoverDefer() bool {
	t := f.t
	d := t.recoverDefer(f.fd)
	if d == nil {
		return false
	}
	fn := t.callee(d.Call)
	reject := func(n ast.Node, what, fix string) bool {
		t.unsupportedFix(n, "a deferred recover: "+what, t.deferredText(fn)+": "+what, fix)
		return false
	}
	if !t.recovers(fn) || docHas(t.declOf(fn).Doc, "//lean:trusted") {
		return reject(d, "the function is //lean:trusted, a method, or in another package, so the model does not know what it does after a panic",
			"Defer a function of the package, with no receiver, that go2lean translates.")
	}
	if at := slices.Index(f.fd.Body.List, ast.Stmt(d)); at < 0 || !f.guards(f.fd.Body.List[:at]) {
		return reject(d, "the defer is not the first statement of the function",
			"Make it the first statement, or put the code after it in a function of its own. Only constants and statements if c { return x } can be before it.")
	}
	defers := 0
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		if _, ok := n.(*ast.DeferStmt); ok {
			defers++
		}
		return true
	})
	if defers > 1 {
		return reject(d, "the function has another defer, which also runs after a panic",
			"Put the code with the other defer in a function of its own.")
	}
	if f.heap {
		return reject(d, "the function (or one that it calls) uses the heap or a package-level variable that changes, and the model does not know their state after a panic",
			"Use them in the caller.")
	}
	if own := t.funcObj(f.fd); t.appendRetHas(own) || t.rec[own] != nil {
		return reject(d, "the function is recursive, or returns an append to its parameter",
			"Put the code after the defer in a function of its own.")
	}
	if v := t.pkg.GoVersion(); v != "" && version.Compare(v, "go1.21") < 0 {
		return reject(d, "the package has "+v+", and before go1.21 recover gives nil for panic(nil)",
			"Use go 1.21 or later in go.mod.")
	}
	for _, r := range f.namedResults() {
		if f.writtenInBody(d, r) && mayHold(r.Type()) && !isError(r.Type()) {
			return reject(d, "the function assigns "+r.Name()+", a result that can hold a slice, a map or a pointer: after a panic it can share memory with a parameter",
				"Assign a local variable, and return it.")
		}
	}
	// A lock that a panic leaves locked, and a Once that it marks as done, are
	// not in the model.
	taint := t.taintFrom(t.usesSync, func(types.Object) bool { return true })
	ok := true
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		if !ok || n == nil {
			return false
		}
		bad := t.usesSync(n)
		for _, u := range t.capUsesIn(n) {
			_, isFunc := u.(*types.Func)
			bad = bad || taint[u] || isFunc && u.Pkg() != t.pkg && t.isDep(u.Pkg())
		}
		if bad {
			ok = reject(n, "the function uses sync, or calls a function of another package or one that does (the model does not know the state of a lock after a panic)",
				"Call it in the caller.")
		}
		return ok
	})
	return ok
}

// deferredText names the deferred function fn, or the literal that it was, in an error.
func (t *translator) deferredText(fn *types.Func) string {
	if t.lifted[fn.Name()] != nil {
		return "a deferred function literal that calls recover"
	}
	return "a deferred call of " + fn.Name() + ", which calls recover"
}

// guards tells if each statement declares constants, or is if c { return x }, where
// nothing writes an argument or reads a named result. Such a return does not run a defer after it, and a
// panic there is one of the function. No variable of these statements is in the rest of
// the function, so the model has them before GoM.recovering.
func (f *funcCtx) guards(stmts []ast.Stmt) bool {
	t := f.t
	for _, s := range stmts {
		if d, ok := s.(*ast.DeclStmt); ok && d.Decl.(*ast.GenDecl).Tok == token.CONST {
			continue
		}
		guard, ok := s.(*ast.IfStmt)
		if !ok || guard.Init != nil || guard.Else != nil || len(guard.Body.List) != 1 {
			return false
		}
		ret, ok := guard.Body.List[0].(*ast.ReturnStmt)
		if !ok || len(ret.Results) == 0 && f.sig.Results().Len() > 0 {
			return false
		}
		ast.Inspect(guard, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit:
				ok = false
			case *ast.CallExpr:
				ok = ok && len(t.inoutArgs(n)) == 0
			case *ast.Ident:
				v, isVar := t.info.Uses[n].(*types.Var)
				ok = ok && !(isVar && f.isNamedResult(v))
			}
			return ok
		})
		if !ok {
			return false
		}
	}
	return true
}

// checkPanicDefers gives an error for a deferred call that Go runs after a
// panic, in a function whose panic matters: one with //lean:on_panic, one that
// recovers, or one that these use. The model ends the function at the panic,
// and in Go the call can end the program (os.Exit) before a caller recovers.
func (f *funcCtx) checkPanicDefers() {
	t := f.t
	why := "a deferred recover"
	if docHas(f.fd.Doc, "//lean:on_panic") {
		why = "//lean:on_panic"
	} else if t.recoverDefer(f.fd) == nil {
		return
	}
	const cause = "Go runs the deferred call after a panic too, where it can end the program, and the model does not run it"
	for _, d := range t.panicDefers(f.fd.Body) {
		t.unsupportedFix(d, "defer in a function with "+why, "a deferred call in a function with "+why+": "+cause,
			"Make the call before each return, or put the code that can panic in a function of its own.")
	}
	t.panicDefersTainted()
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		for _, u := range t.capUsesIn(n) {
			if u != types.Object(t.funcObj(f.fd)) && t.panicDefersReaches(u) {
				t.unsupportedFix(n, "a use of a function with a defer in a function with "+why,
					"a use of "+u.Name()+" in a function with "+why+": it has a deferred call, or uses a function with one: "+cause,
					"Make the deferred call before each return.")
				break
			}
		}
		return true
	})
}

// panicDefers gives the defer statements in n that the model does not run after
// a panic, and whose call can do more than change memory: not those of a
// function that calls recover, which the model has, and not an unlock or a Done
// (unlocks).
func (t *translator) panicDefers(n ast.Node) []*ast.DeferStmt {
	var out []*ast.DeferStmt
	ast.Inspect(n, func(n ast.Node) bool {
		if d, ok := n.(*ast.DeferStmt); ok && !t.unlocks(d.Call) && !t.anyRecovers(t.callee(d.Call)) {
			out = append(out, d)
		}
		return true
	})
	return out
}

// panicDefersTainted computes, once, the functions of the package that reach a
// defer statement that panicDefers finds (see taintFrom).
func (t *translator) panicDefersTainted() {
	if t.deferTaint == nil {
		t.deferTaint = t.taintFrom(func(n ast.Node) bool { return len(t.panicDefers(n)) > 0 }, t.panicDefersDep)
	}
}

// panicDefersReaches tells if u reaches a defer statement that panicDefers
// finds.
func (t *translator) panicDefersReaches(u types.Object) bool {
	if u.Pkg() != nil && u.Pkg() != t.pkg {
		return t.panicDefersDep(u)
	}
	return t.deferTaint[u]
}

// panicDefersDep is panicDefersReaches for a function of another package of the
// program.
func (t *translator) panicDefersDep(u types.Object) bool {
	f, ok := u.(*types.Func)
	if !ok || !t.isDep(u.Pkg()) {
		return false
	}
	m := t.depModelOf(f)
	return m.err == nil && m.deferTaint[funcKey(f)]
}

// panicDeferNames gives the functions of the package that reach a defer
// statement that panicDefers finds, by funcKey, for the packages that use it
// (see depModel).
func (t *translator) panicDeferNames() map[string]bool {
	t.panicDefersTainted()
	out := map[string]bool{}
	for obj := range t.deferTaint {
		if f, ok := obj.(*types.Func); ok {
			out[funcKey(f)] = true
		}
	}
	return out
}

// appendRetHas tells if fn returns an append to its parameter.
func (t *translator) appendRetHas(fn *types.Func) bool {
	_, ok := t.appendRetOf(fn)
	return ok
}

// usesSync tells if n is a call of a function or a method of sync.
func (t *translator) usesSync(n ast.Node) bool {
	c, ok := n.(*ast.CallExpr)
	if !ok {
		return false
	}
	fn := t.callee(c)
	return fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "sync"
}

// unlocks tells if c is a call of Unlock, RUnlock or Done of a type of sync.
// Other calls of sync can run code of the program (Once.Do) or wait for ever
// (WaitGroup.Wait), and so can those of the interface sync.Locker.
func (t *translator) unlocks(c *ast.CallExpr) bool {
	if !t.usesSync(c) {
		return false
	}
	fn := t.callee(c)
	recv := fn.Type().(*types.Signature).Recv()
	return recv != nil && !types.IsInterface(recv.Type()) && slices.Contains([]string{"Unlock", "RUnlock", "Done"}, fn.Name())
}

// writtenInBody tells if the function can write the named result r other than
// in a return with values: it assigns r or a part of it, or takes its address
// other than in the defer statement d.
func (f *funcCtx) writtenInBody(d *ast.DeferStmt, r types.Object) bool {
	t := f.t
	found := false
	root := func(e ast.Expr) {
		v := directRoot(t.info, e)
		found = found || v != nil && types.Object(v) == r
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		if n == ast.Node(d) || n == nil || found {
			return false
		}
		placesWritten(t.info, n, root)
		switch n := n.(type) {
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				root(n.X)
			}
		case *ast.SliceExpr:
			root(n.X)
		case *ast.SelectorExpr:
			if sel := t.info.Selections[n]; sel != nil && sel.Kind() == types.MethodVal {
				root(n.X)
			}
		case *ast.CallExpr:
			for _, a := range t.inoutArgs(n) {
				root(a)
			}
		}
		return !found
	})
	return found
}

// recoverBody writes the body of a function with a deferred recover. The statements
// before the defer are guards. body writes the ones after it at an indent.
func (f *funcCtx) recoverBody(body func(stmts []ast.Stmt, ind int)) {
	t := f.t
	d := t.recoverDefer(f.fd)
	at := slices.Index(f.fd.Body.List, ast.Stmt(d))
	call := d.Call
	fn := t.callee(call)
	params := fn.Type().(*types.Signature).Params()

	// The arguments. Go evaluates them at the defer, before a panic that it
	// recovers, so a parameter that the body changes has its first value there.
	changed := map[types.Object]string{}
	for p, n := range f.paramNames {
		changed[p], f.names[p] = f.names[p], n
	}
	for _, s := range f.fd.Body.List[:at] {
		f.stmt(s, 1)
	}
	args := make([]string, len(call.Args))
	result := make([]int, len(call.Args)) // the result whose address it gets, or -1
	seen := map[int]bool{}
	readsResult := func(e ast.Expr) bool {
		found := false
		ast.Inspect(e, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			found = found || ok && slices.Contains(f.results, t.info.Uses[id])
			return !found
		})
		return found
	}
	ok := params.Len() == len(call.Args) && !call.Ellipsis.IsValid() && !fn.Type().(*types.Signature).Variadic()
	for i, a := range call.Args {
		if !ok {
			break
		}
		result[i] = -1
		if u, isU := ast.Unparen(a).(*ast.UnaryExpr); isU && u.Op == token.AND {
			if id, isID := ast.Unparen(u.X).(*ast.Ident); isID {
				result[i] = slices.Index(f.results, t.info.Uses[id])
			}
			ok = result[i] >= 0 && !seen[result[i]]
			seen[result[i]] = true
			continue
		}
		if readsResult(a) {
			t.unsupportedFix(a, "an argument of a deferred recover that reads a named result",
				"an argument of "+t.deferredText(fn)+", that reads a named result (the result is still zero there)",
				"Pass the zero value.")
			return
		}
		ok = !mayHold(params.At(i).Type())
		if ok {
			args[i] = f.tmp("d")
			f.line(1, fmt.Sprintf("let %s : %s := %s", args[i], t.leanType(params.At(i).Type(), a), strip(f.valueAs(a, params.At(i).Type()))))
		}
	}
	if !ok && t.lifted[fn.Name()] != nil {
		t.unsupportedFix(call, "a variable in a deferred recover that is not a named result, or holds memory",
			"a deferred function literal that calls recover, and uses a variable that is not a named result and that changes or holds a slice, a map or a pointer",
			"Set only named results in it, and read only values that hold no slice, map or pointer and do not change.")
		return
	}
	if !ok {
		t.unsupportedFix(call, "an argument of a deferred recover that is not the address of a named result, a number or a string",
			"an argument of "+t.deferredText(fn)+", that is not the address of a named result (each at most once), a number or a string",
			"Pass &err for a named result err, and values that hold no slice, map or pointer.")
		return
	}

	maps.Copy(f.names, changed)

	recovering := "GoM.recovering"
	if f.io {
		// How many inputs the body read before a panic is unknown, and what it
		// wrote can depend on them: so on the world at the call too.
		f.world = f.tmp("world")
		f.line(1, "let "+f.world+" ← get")
		recovering = "GoIO.recovering " + strconv.Quote(f.lostPlace("world"))
	}
	f.line(1, "match (← "+recovering+" (α := "+f.resultTypeText+") (do")
	start := f.b.Len()
	body(f.fd.Body.List[at+1:], 4)
	text := f.b.String()
	f.b.Reset()
	f.b.WriteString(text[:start] + strings.TrimSuffix(text[start:], "\n") + ")) with\n")

	n := len(f.resultNames)
	arm := func(vals []string, panics bool) {
		term := t.funcLeanName(fn) + " " + strconv.FormatBool(panics)
		for i, a := range args {
			if result[i] >= 0 {
				a = "(some " + atom(vals[result[i]]) + ")"
			}
			term += " " + a
		}
		inout := t.inoutOf(fn)
		nres := t.resultCount(call)
		r := "_"
		if len(inout) > 0 {
			r = f.tmp("r")
		}
		f.line(2, fmt.Sprintf("let %s ← %s", r, term))
		for k, i := range inout {
			if result[i] >= 0 {
				vals[result[i]] = fmt.Sprintf("(%s%s.getD default)", r, proj(nres+k, nres+len(inout)))
			}
		}
		if len(vals) == 0 {
			f.line(2, "return ()")
			return
		}
		f.line(2, "return "+tuple(vals))
	}
	var vals []string
	for i := 0; i < n; i++ {
		vals = append(vals, f.tmp("rv"))
	}
	for _, p := range f.inout {
		vals = append(vals, f.tmp(p.Name()))
	}
	pat := "_"
	if len(vals) > 0 {
		pat = tuple(append([]string{}, vals...))
	}
	f.line(1, "| some "+pat+" =>")
	arm(vals, false)

	f.line(1, "| none =>")
	vals = nil
	for i := 0; i < n; i++ {
		ty := f.sig.Results().At(i).Type()
		tn := f.tmp("rv")
		v := t.zero(ty, f.fd)
		if i < len(f.results) && f.results[i].Name() != "_" && f.writtenInBody(d, f.results[i]) {
			f.lostLength = false
			v = f.lostMemory(ty, fmt.Sprintf("(%s : %s)", strip(v), t.leanType(ty, f.fd)), f.results[i].Name(), 3)
			if f.lostLength {
				t.unsupportedFix(d, "a deferred recover: the function assigns a result with an array in it",
					t.deferredText(fn)+": the function assigns "+f.results[i].Name()+", a result with an array in it whose length the model does not know after a panic",
					"Assign a local variable, and return it.")
			}
		}
		f.line(2, fmt.Sprintf("let %s : %s := %s", tn, t.leanType(ty, f.fd), strip(v)))
		vals = append(vals, tn)
	}
	for _, p := range f.inout {
		tn := f.tmp(p.Name())
		f.kept = t.keptFields(f.fd, p.(*types.Var))
		f.line(2, fmt.Sprintf("let %s : %s := %s", tn, t.leanType(p.Type(), f.fd), strip(f.lostMemory(p.Type(), f.paramNames[p], p.Name(), 3))))
		vals = append(vals, tn)
	}
	arm(vals, true)
}

// lost gives an unknown value for a place that the function can write before
// a panic: a function of the place and of the arguments of the call.
func (f *funcCtx) lost(place string) string {
	return "(GoM.lost " + f.lostArgs(place) + ")"
}

func (f *funcCtx) lostArgs(place string) string {
	var ps []string
	for _, p := range allParams(f.sig) {
		ps = append(ps, f.paramNames[p])
	}
	if f.world != "" {
		ps = append(ps, f.world+".tick")
	}
	args := "()"
	if len(ps) > 0 {
		args = tuple(ps)
	}
	return strconv.Quote(f.lostPlace(place)) + " " + args
}

// lostPlace names a place of the function in the model, for GoM.lost.
func (f *funcCtx) lostPlace(place string) string {
	return f.t.pkg.Path() + "." + declName(f.fd) + "." + place
}

// lostMemory gives what the caller knows after a panic of the memory of a
// parameter or a result that the function writes. v is its value at the call.
// It sets f.lostLength if it loses the length of an array. The length
// of a slice parameter and of each array is the same, and so is a field of
// keptFields; a pointer parameter that is nil stays nil. The rest is unknown.
func (f *funcCtx) lostMemory(ty types.Type, v, place string, depth int) string {
	t := f.t
	switch u := t.substType(ty).Underlying().(type) {
	case *types.Slice:
		if place != "" && !strings.Contains(place, ".") {
			return fmt.Sprintf("(Slice.lost %s %s)", f.lostArgs(place), atom(v))
		}
	case *types.Array:
		f.lostLength = f.lostLength || hasArray(u.Elem())
		return fmt.Sprintf("(Slice.lost %s %s)", f.lostArgs(place), atom(v))
	case *types.Pointer:
		if strings.Contains(place, ".") {
			break // a field: the function can set it to another pointer
		}
		x := f.tmp("v")
		return fmt.Sprintf("(%s.map fun %s => %s)", atom(v), x, strip(f.lostMemory(u.Elem(), x, place+".*", depth)))
	case *types.Struct:
		n, ok := types.Unalias(ty).(*types.Named)
		if !ok || n.Obj().Pkg() != t.pkg || depth == 0 || u.NumFields() == 0 {
			break
		}
		var fields []string
		keeps := false
		for i := 0; i < u.NumFields(); i++ {
			fld := u.Field(i)
			if fld.Embedded() || fld.Name() == "_" {
				f.lostLength = f.lostLength || hasArray(ty)
				return f.lost(place)
			}
			if f.kept[fld.Origin()] && strings.Count(place, ".") == 1 {
				keeps = true
				fields = append(fields, t.fieldInit(ty, fld.Name(), v+"."+leanField(fld.Name()), f.fd))
				continue
			}
			if hasArray(fld.Type()) {
				keeps = true
			}
			fields = append(fields, t.fieldInit(ty, fld.Name(), strip(f.lostMemory(fld.Type(), v+"."+leanField(fld.Name()), place+"."+fld.Name(), depth-1)), f.fd))
		}
		if keeps {
			return fmt.Sprintf("({ %s } : %s)", strings.Join(fields, ", "), t.leanType(ty, f.fd))
		}
	}
	f.lostLength = f.lostLength || hasArray(ty)
	return f.lost(place)
}

// hasArray tells if a value of the type has an array in its own memory: not
// behind a pointer, a slice or a map.
func hasArray(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Array:
		return true
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if hasArray(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

// keptFields gives the fields of the struct behind the pointer parameter p of
// fd that no code can write in a call of fd, nor the memory behind them: fd, and
// each function of the package that gets p from it, only reads the field. It is a
// field of a basic type, a //lean:reads slice, which has its own checks of the
// elements (readfield.go), or a pointer of which each use reads a value of a basic
// type behind it, so that the memory gets no other name. The model gives such a field
// back as it was also without a panic. It is empty if p goes anywhere else, as to another package, a function value or
// another variable, or if a trusted function takes an address in the struct, itself or in
// a function that it calls: with unsafe or in assembly, it reaches each field.
func (t *translator) keptFields(fd *ast.FuncDecl, p *types.Var) map[*types.Var]bool {
	ptr, ok := types.Unalias(p.Type()).(*types.Pointer)
	if !ok {
		return nil
	}
	st, ok := ptr.Elem().Underlying().(*types.Struct)
	if !ok {
		return nil
	}
	kept := map[*types.Var]bool{}
	for i := 0; i < st.NumFields(); i++ {
		switch st.Field(i).Type().Underlying().(type) {
		case *types.Basic, *types.Pointer:
			kept[st.Field(i).Origin()] = true
		case *types.Slice:
			kept[st.Field(i).Origin()] = t.isReadField(st.Field(i))
		}
	}
	type use struct {
		p       *types.Var
		trusted bool // a trusted function called the function, or it is one
	}
	seen := map[use]bool{}
	var visit func(fd *ast.FuncDecl, p *types.Var, trusted bool) bool
	visit = func(fd *ast.FuncDecl, p *types.Var, trusted bool) bool {
		if fd == nil || fd.Body == nil {
			return false
		}
		trusted = trusted || docHas(fd.Doc, "//lean:trusted")
		if seen[use{p, trusted}] {
			return true
		}
		seen[use{p, trusted}] = true
		callee := func(fd *ast.FuncDecl, p *types.Var) bool { return visit(fd, p, trusted) }
		ok := true
		var path []ast.Node // the nodes around n
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if n == nil {
				path = path[:len(path)-1]
				return true
			}
			if id, isID := n.(*ast.Ident); isID && t.info.Uses[id] == types.Object(p) {
				ok = ok && t.keepsIn(id, path, kept, callee) && !(trusted && t.addressIn(id, path))
			}
			path = append(path, n)
			return true
		})
		return ok
	}
	if !visit(fd, p, false) {
		return nil
	}
	return kept
}

// keepsIn looks at one use of a pointer parameter, with the nodes around it. It
// removes a field that the use can write from kept, and gives false if the use
// can write any field. visit looks at a parameter of another function.
func (t *translator) keepsIn(id *ast.Ident, path []ast.Node, kept map[*types.Var]bool, visit func(*ast.FuncDecl, *types.Var) bool) bool {
	// up gives the nearest node around that is no parenthesis, and the
	// expression in it.
	i := len(path)
	up := func(e ast.Expr) (ast.Node, ast.Expr) {
		for i--; i >= 0; i-- {
			p, ok := path[i].(*ast.ParenExpr)
			if !ok {
				return path[i], e
			}
			e = p
		}
		return nil, e
	}
	arg := func(call *ast.CallExpr, k int) bool {
		fn := t.callee(call)
		if fn == nil || fn.Pkg() != t.pkg {
			return false
		}
		fn = fn.Origin()
		sig := fn.Type().(*types.Signature)
		ps := allParams(sig)
		if sig.Recv() != nil {
			k++
		}
		if k >= len(ps) || sig.Variadic() && k == len(ps)-1 {
			return false
		}
		if _, ptr := types.Unalias(ps[k].Type()).(*types.Pointer); !ptr {
			// *p is copied, and the copy has the same pointers.
			maps.DeleteFunc(kept, func(v *types.Var, _ bool) bool { return isPointerType(v.Type()) })
			return k == 0 && sig.Recv() != nil && !types.IsInterface(ps[k].Type())
		}
		return visit(t.declOf(fn), ps[k])
	}
	parent, e := up(id)
	switch x := parent.(type) {
	case *ast.BinaryExpr:
		return true // p == nil
	case *ast.CallExpr:
		for k, a := range x.Args {
			if a == e {
				return arg(x, k)
			}
		}
		return false
	case *ast.SelectorExpr:
		sel := t.info.Selections[x]
		if sel == nil || len(sel.Index()) != 1 {
			return false
		}
		outer, e := up(x)
		if sel.Kind() != types.FieldVal {
			call, ok := outer.(*ast.CallExpr)
			return ok && call.Fun == e && arg(call, -1)
		}
		read := true
		if v := sel.Obj().(*types.Var); isPointerType(v.Type()) {
			// Go to the value that the code reads behind the pointer.
		behind:
			for {
				switch y := outer.(type) {
				case *ast.StarExpr:
				case *ast.SelectorExpr:
					if t.info.Selections[y].Kind() != types.FieldVal {
						break behind
					}
				case *ast.IndexExpr:
					if y.X != e {
						break behind
					}
				default:
					break behind
				}
				outer, e = up(outer.(ast.Expr))
			}
			_, read = t.typeOf(e).Underlying().(*types.Basic)
		}
		switch y := outer.(type) {
		case *ast.AssignStmt:
			read = read && !slices.Contains(y.Lhs, e)
		case *ast.IncDecStmt, *ast.SelectorExpr:
			read = false // a method of the type of the field can write it
		case *ast.RangeStmt:
			read = read && y.Key != e && y.Value != e
		case *ast.UnaryExpr:
			read = read && y.Op != token.AND
		}
		if !read {
			delete(kept, sel.Obj().(*types.Var).Origin())
		}
		return true
	}
	return false
}

// addressIn tells if the use of a pointer parameter, with the nodes around it,
// takes the address of a part of the struct behind it: &p.f, p.f[:] of an array, or
// p.f.m(). An address in other memory, as &p.s[i] of a slice, is not one.
func (t *translator) addressIn(id *ast.Ident, path []ast.Node) bool {
	var e ast.Expr = id
	// inside tells if a part of e is in the struct.
	inside := func() bool {
		if ast.Unparen(e) == id {
			return true
		}
		switch t.typeOf(e).Underlying().(type) {
		case *types.Struct, *types.Array:
			return true
		}
		return false
	}
	for i := len(path) - 1; i >= 0; i-- {
		switch x := path[i].(type) {
		case *ast.ParenExpr:
		case *ast.UnaryExpr:
			return x.Op == token.AND
		case *ast.SliceExpr:
			return x.X == e && inside()
		case *ast.SelectorExpr:
			if t.info.Selections[x].Kind() != types.FieldVal {
				return path[i] != path[len(path)-1] // p.m() is a call with p
			}
			if !inside() {
				return false
			}
		case *ast.IndexExpr:
			if x.X != e || !inside() {
				return false
			}
		default:
			return false
		}
		e = path[i].(ast.Expr)
	}
	return false
}

// trustedFunc tells if fn, a function of the package, is //lean:trusted.
func (t *translator) trustedFunc(fn *types.Func) bool {
	fd := t.declOf(fn)
	return fd != nil && docHas(fd.Doc, "//lean:trusted")
}

// lenAtPanic tells if e, the argument of len in a //lean:on_panic condition,
// has the same length at the panic as at the call, also if the function writes
// it: a slice parameter, or the array behind a pointer parameter.
func (c *specCtx) lenAtPanic(e ast.Expr) bool {
	if c.d.kind != "on_panic" {
		return false
	}
	x := ast.Unparen(e)
	if s, ok := x.(*ast.StarExpr); ok {
		if _, ok := c.info.Types[e].Type.Underlying().(*types.Array); !ok {
			return false
		}
		x = ast.Unparen(s.X)
	}
	id, ok := x.(*ast.Ident)
	if !ok {
		return false
	}
	v, ok := c.info.Uses[id].(*types.Var)
	if !ok || !slices.Contains(c.f.inout, types.Object(v)) {
		return false
	}
	switch c.info.Types[e].Type.Underlying().(type) {
	case *types.Slice, *types.Array:
		return true
	}
	return false
}
