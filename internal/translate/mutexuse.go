package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"
)

// checkMutexUse rejects the uses of a mutex that are wrong on a path of a
// function, in one goroutine (issues #59 and #972).
//
// A sync.Mutex and a sync.RWMutex have no state in the model (sys.go): the
// calls do nothing. In Go, a second Lock of a mutex that the goroutine holds
// waits forever (a deadlock), and an Unlock of a mutex that is not locked is
// a fatal error that ends the program: no recover catches it. So a proof
// that a function returns would be wrong for such a function.
//
// The state of a mutex when the function starts is not known: a caller can
// hold it. So checkMutexUse follows the body from each state that the mutex
// can have at the start (startStates), on all the paths together, and drops a
// start for which one path has a misuse:
//
//   - a Lock of a mutex that is locked or read-locked, and an RLock of one
//     that is locked, or that a caller read-locked: a deadlock;
//   - an Unlock of a mutex that is not locked, and an RUnlock of one that is
//     not read-locked: a fatal error;
//   - a deferred call that is one of these, at a return or at a panic.
//
// If no start is left, the function is wrong for each caller, and that is an
// error. If one is left, the function is right for a caller that gives the
// mutex in that state (a helper that unlocks what its caller locked).
//
// A path is a path of the statements: a condition can be true and false each
// time, so `if a { mu.Lock() }; if a { mu.Unlock() }` is an error. A mutex in
// a new value of the function (newAt) is free (lockNew), until the function
// calls a function after the value escapes (uses). The body of a function
// literal is followed as a function of its own.
//
// It does not find a misuse through another function: a helper or a function
// literal that locks a mutex that the caller holds, a caller that does not hold
// the mutex that the function unlocks. Nor does it know two names for one mutex.
// docs/trust.md has these limits, and the differential test (internal/diff,
// TestLockMisuse) shows them.
func (f *funcCtx) checkMutexUse(ty *ast.FuncType, body *ast.BlockStmt) {
	if body == nil {
		return
	}
	if !f.isTrusted() {
		f.checkMutexCopies(body)
	}
	w := &mutexWalk{f: f, keys: map[string]*mutexKey{}, dropped: map[string]map[lockState]token.Pos{},
		wrong: map[string]bool{}, catches: f.catchesPanic()}
	ast.Inspect(body, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok {
			w.mutexOp(e) // a write before the first call changes the state too
		}
		_, isLit := n.(*ast.FuncLit)
		return !isLit
	})
	st := mutexState{}
	if ty.Results != nil {
		for _, r := range ty.Results.List {
			for _, id := range r.Names { // it starts with the zero value
				w.assign(id, nil, true, st)
			}
		}
	}
	if st = w.stmts(body.List, st); st != nil {
		w.atReturn(st, body.Rbrace, "a return")
	}
	ast.Inspect(body, func(n ast.Node) bool {
		if lit, ok := n.(*ast.FuncLit); ok {
			f.checkMutexUse(lit.Type, lit.Body)
			return false // it looks at the literals in the literal
		}
		return true
	})
}

// isTrusted tells if the contract of the function is an axiom. It says nothing
// of a function that does not return, so a mutex that go2lean cannot follow is
// not an error in it.
func (f *funcCtx) isTrusted() bool { return f.fd != nil && docHas(f.fd.Doc, "//lean:trusted") }

// catchesPanic tells if a contract of the function can say what is true after
// a panic in it: it recovers, or it has //lean:on_panic.
func (f *funcCtx) catchesPanic() bool {
	return f.fd != nil && (f.t.recoverDefer(f.fd) != nil || docHas(f.fd.Doc, "//lean:on_panic"))
}

// lockState is the state of a mutex, with the locks of the goroutine only: a
// positive number is the number of read locks.
type lockState int

const (
	lockFree    lockState = 0
	lockHeld    lockState = -1
	lockNew     lockState = -2 // only a start: the mutex of a new value, which is free
	lockMaxRead lockState = 8  // go2lean counts the read locks to here
	lockOver    lockState = 98 // more read locks than that, and the count is lost
	lockMany    lockState = 99 // a caller has more read locks than the function unlocks
)

// startStates has the states that a mutex can have when the function starts.
var startStates = func() []lockState {
	out := []lockState{lockFree, lockHeld}
	for n := lockState(1); n <= lockMaxRead; n++ {
		out = append(out, n)
	}
	return append(out, lockMany)
}()

// after gives the state after a call of a method in the state s, and the
// reason if the call is a fatal error or waits forever.
func (s lockState) after(method string) (next lockState, why string) {
	switch method {
	case "Lock":
		switch s {
		case lockFree:
			return lockHeld, ""
		case lockHeld:
			return s, "it is locked"
		}
		return s, "it is read-locked"
	case "RLock":
		switch s {
		case lockHeld:
			return s, "it is locked"
		case lockMaxRead:
			return lockOver, ""
		case lockOver, lockMany:
			return s, ""
		}
		return s + 1, ""
	case "Unlock":
		switch s {
		case lockHeld:
			return lockFree, ""
		case lockFree:
			return s, "this function unlocked it, or never locked it"
		}
		return s, "this function read-locked it, and did not lock it"
	}
	switch s { // RUnlock
	case lockFree:
		return s, "this function unlocked it, or never locked it"
	case lockHeld:
		return s, "this function locked it, and did not read-lock it"
	case lockOver:
		return s, "go2lean does not count so many read locks"
	case lockMany:
		return s, ""
	}
	return s - 1, ""
}

// mutexCase is what one or more paths to a point of the body give a mutex.
type mutexCase struct {
	start lockState // the state when the function starts, or lockNew
	now   lockState
	// deferred has the methods of the deferred calls, with a space before
	// each, in the order of the defer statements.
	deferred string
	// escaped tells that a function can have the new value: a call can lock it.
	escaped bool
}

// used tells if the function changed the mutex, or will at the return.
func (c mutexCase) used() bool {
	return c.deferred != "" || c.now != c.start && (c.start != lockNew || c.now != lockFree)
}

// mutexState has the cases of each mutex at a point of the body, by its key.
// A mutex with no entry has the cases of the start. A nil mutexState is a
// point that no path reaches.
type mutexState map[string]map[mutexCase]bool

func (s mutexState) clone() mutexState {
	if s == nil {
		return nil
	}
	out := mutexState{}
	for k, cases := range s {
		out[k] = maps.Clone(cases)
	}
	return out
}

// mutexKey names a mutex: two expressions with one id give one mutex, if no
// variable in them changes between the two.
type mutexKey struct {
	id    string
	name  string        // the Go text
	path  []mutexStep   // from the variable to the mutex
	index [][]mutexStep // the variables and the fields in the indexes
}

// mutexStep is one step of a path: a variable, a field, a pointer or an index.
type mutexStep struct {
	text string
	kind byte // 'v', 'f', '*', 'i' (an index), 'c' (an index that is a constant)
	v    *types.Var
}

func pathID(path []mutexStep) string {
	var b strings.Builder
	for _, s := range path {
		b.WriteString(s.text)
	}
	return b.String()
}

// mayBe tells if two steps can be the same step.
func (s mutexStep) mayBe(o mutexStep) bool {
	isIndex := func(k byte) bool { return k == 'i' || k == 'c' }
	return s.text == o.text || isIndex(s.kind) && isIndex(o.kind) && (s.kind == 'i' || o.kind == 'i')
}

type mutexWalk struct {
	f    *funcCtx
	keys map[string]*mutexKey
	// dropped has the start states for which a path has a misuse, and its place.
	dropped map[string]map[lockState]token.Pos
	// wrong has the mutexes that have an error: one error for each is enough.
	wrong   map[string]bool
	targets []*jumpFrame
	catches bool
}

// jumpFrame is a statement that a break or a continue can leave.
type jumpFrame struct {
	loop      bool
	brk, cont mutexState
}

// starts gives the cases of a mutex that a caller can hold.
func starts() map[mutexCase]bool {
	out := map[mutexCase]bool{}
	for _, s := range startStates {
		out[mutexCase{start: s, now: s}] = true
	}
	return out
}

func (w *mutexWalk) cases(st mutexState, id string) map[mutexCase]bool {
	if c, ok := st[id]; ok {
		return c
	}
	return starts()
}

// merge gives the state after two paths: the cases of both.
func (w *mutexWalk) merge(a, b mutexState) mutexState {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	out := mutexState{}
	for _, m := range []mutexState{a, b} {
		for id := range m {
			if out[id] == nil {
				out[id] = maps.Clone(w.cases(a, id))
				maps.Copy(out[id], w.cases(b, id))
			}
		}
	}
	return out
}

func equalStates(a, b mutexState) bool {
	return (a == nil) == (b == nil) && maps.EqualFunc(a, b, maps.Equal[map[mutexCase]bool, map[mutexCase]bool])
}

// uses follows the calls in a statement or an expression, and the variables that
// escape in it. A new value that a program function, a function value or a
// store has is one that a later call can lock: so at a call, an escaped mutex
// that is free gets each state that a caller can give. A deferred call has not
// run: only its arguments have.
func (w *mutexWalk) uses(n ast.Node, st mutexState) {
	t := w.f.t
	escaped := map[*types.Var]bool{}
	call := false
	var stack []ast.Node
	lits := 0
	ast.Inspect(n, func(n ast.Node) bool {
		if n == nil {
			if _, ok := stack[len(stack)-1].(*ast.FuncLit); ok {
				lits--
			}
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		switch n := n.(type) {
		case *ast.FuncLit:
			lits++
		case *ast.Ident:
			if v, ok := t.info.Uses[n].(*types.Var); ok && !w.f.plainUse(stack) {
				escaped[v] = true
			}
		case *ast.CallExpr:
			if lits > 0 || t.info.Types[n.Fun].IsType() || mutexMethod(t.callee(n)) != "" {
				break
			}
			if len(stack) > 1 {
				if _, ok := stack[len(stack)-2].(*ast.DeferStmt); ok {
					break
				}
			}
			if _, ok := t.info.Uses[identOf(n.Fun)].(*types.Builtin); !ok {
				call = true
			}
			for _, e := range w.f.elementWrites(n) {
				var index [][]mutexStep
				if to, ok := w.path(e, &index); ok {
					to = append(to, mutexStep{text: "*", kind: '*'}, mutexStep{text: "[?]", kind: 'i'})
					w.write(n.Pos(), types.ExprString(n), to, false, nil, false, st)
				}
			}
		}
		return true
	})
	for id := range st {
		root := w.keys[id].path[0].v
		cases := map[mutexCase]bool{}
		for c := range st[id] {
			c.escaped = c.start == lockNew && (c.escaped || escaped[root])
			if !call || !c.escaped || c.now != lockFree {
				cases[c] = true
				continue
			}
			for _, s := range startStates {
				cases[mutexCase{start: s, now: s, deferred: c.deferred}] = true
			}
		}
		st[id] = cases
	}
}

// elementWrites gives the arguments of a call of a builtin function or of the
// standard library whose elements the call can write.
func (f *funcCtx) elementWrites(c *ast.CallExpr) []ast.Expr {
	info := f.t.info
	args := c.Args
	switch {
	case isBuiltinCall(info, c, "copy"):
		args = args[:1]
	case isBuiltinCall(info, c, "clear"), isBuiltinCall(info, c, "delete"):
	case isBuiltinCall(info, c, "append"):
		x, ok := ast.Unparen(args[0]).(*ast.SliceExpr)
		if !ok {
			return nil // it writes after the last element
		}
		args = []ast.Expr{x}
	default:
		fn := f.t.callee(c)
		if fn == nil || fn.Pkg() == nil || !isStdPath(fn.Pkg().Path()) || slices.Contains([]string{"fmt", "log", "errors"}, fn.Pkg().Path()) {
			return nil
		}
	}
	var out []ast.Expr
	for _, a := range args {
		for {
			x, ok := ast.Unparen(a).(*ast.SliceExpr)
			if !ok {
				break
			}
			a = x.X
		}
		switch info.TypeOf(a).Underlying().(type) {
		case *types.Slice, *types.Map:
			out = append(out, a)
		}
	}
	return out
}

// plainUse tells if the use of a variable at the end of the stack cannot give
// another function a mutex that the variable has or points to.
func (f *funcCtx) plainUse(stack []ast.Node) bool {
	for _, n := range stack {
		if _, ok := n.(*ast.FuncLit); ok {
			return false
		}
	}
	i := len(stack) - 1
	e := stack[i].(ast.Expr)
	for ; i > 0; i-- {
		switch p := stack[i-1].(type) {
		case *ast.ParenExpr:
			e = p
			continue
		case *ast.StarExpr:
			e = p
			continue
		case *ast.IndexExpr:
			if p.X == e {
				e = p
				continue
			}
		case *ast.SelectorExpr:
			if s := f.t.info.Selections[p]; s != nil && s.Kind() == types.FieldVal {
				e = p
				continue
			}
			if i > 1 {
				if c, ok := stack[i-2].(*ast.CallExpr); ok && mutexMethod(f.t.callee(c)) != "" {
					return true
				}
			}
			if fn, ok := f.t.info.Uses[p.Sel].(*types.Func); ok && fn.Signature().Recv() != nil {
				recv := fn.Signature().Recv().Type()
				return !types.IsInterface(recv) && !sharesMutex(recv) // the method gets a copy
			}
			return false
		case *ast.AssignStmt:
			if slices.Contains(p.Lhs, e) {
				return true // a write of it: see assign
			}
		case *ast.BinaryExpr:
			return true // p == nil
		case *ast.CallExpr:
			if isBuiltinCall(f.t.info, p, "len") || isBuiltinCall(f.t.info, p, "cap") || isBuiltinCall(f.t.info, p, "delete") {
				return true
			}
		case *ast.SliceExpr:
			if p.X == e {
				return false // the slice has the same mutexes
			}
		}
		break
	}
	return !reachesMutex(f.t.info.TypeOf(e), map[types.Type]bool{})
}

// newAt tells if the mutex at the end of the path from the value e is the
// mutex of a new value, which nothing locked.
func (f *funcCtx) newAt(e ast.Expr, path []mutexStep) bool {
	info := f.t.info
	rest := func(kinds string) ([]mutexStep, bool) {
		if len(path) < len(kinds) {
			return nil, false
		}
		for i := range kinds {
			k := path[i].kind
			if k == 'c' {
				k = 'i'
			}
			if k != kinds[i] {
				return nil, false
			}
		}
		return path[len(kinds):], true
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return info.Types[e].IsNil()
	case *ast.UnaryExpr:
		in, ok := rest("*")
		return ok && e.Op == token.AND && f.newAt(e.X, in)
	case *ast.IndexExpr: // an element of a new value
		in := []mutexStep{{text: "*", kind: '*'}, {text: "[?]", kind: 'i'}}
		switch info.TypeOf(e.X).Underlying().(type) {
		case *types.Array:
			in = in[1:]
		case *types.Slice:
		default:
			return false
		}
		return f.newAt(e.X, append(in, path...))
	case *ast.StarExpr:
		return f.newAt(e.X, append([]mutexStep{{text: "*", kind: '*'}}, path...))
	case *ast.SliceExpr:
		return f.newAt(e.X, path) // of a slice or a pointer to an array
	case *ast.SelectorExpr: // a field of a new value
		s := info.Selections[e]
		if s == nil || s.Kind() != types.FieldVal {
			return false
		}
		var in []mutexStep
		ty := info.TypeOf(e.X)
		for _, i := range s.Index() { // the embedded fields too
			if p, ok := ty.Underlying().(*types.Pointer); ok {
				in = append(in, mutexStep{text: "*", kind: '*'})
				ty = p.Elem()
			}
			st, ok := ty.Underlying().(*types.Struct)
			if !ok {
				return false
			}
			in = append(in, mutexStep{text: "." + st.Field(i).Name(), kind: 'f'})
			ty = st.Field(i).Type()
		}
		return f.newAt(e.X, append(in, path...))
	case *ast.CallExpr:
		switch {
		case isBuiltinCall(info, e, "make"):
			return true
		case isBuiltinCall(info, e, "new"):
			return info.Types[e.Args[0]].IsType()
		case info.Types[e.Fun].IsType():
			return f.newAt(e.Args[0], path)
		}
	case *ast.CompositeLit:
		ty := info.TypeOf(e).Underlying()
		if p, ok := ty.(*types.Pointer); ok { // {…} for &T{…} in a slice
			if path, ok = rest("*"); !ok {
				return false
			}
			ty = p.Elem().Underlying()
		}
		if len(path) == 0 {
			return true
		}
		kinds := "*i"
		switch ty := ty.(type) {
		case *types.Struct:
			for i, x := range e.Elts {
				name := ty.Field(i).Name()
				if kv, ok := x.(*ast.KeyValueExpr); ok {
					name, x = kv.Key.(*ast.Ident).Name, kv.Value
				}
				if path[0].text == "."+name {
					return f.newAt(x, path[1:])
				}
			}
			return true
		case *types.Array:
			kinds = "i"
		}
		in, ok := rest(kinds)
		for _, x := range e.Elts {
			if kv, isKV := x.(*ast.KeyValueExpr); isKV {
				x = kv.Value
			}
			ok = ok && f.newAt(x, in)
		}
		return ok
	}
	return false
}

// appendTo gives e if it is append(l, …), or nil.
func (f *funcCtx) appendTo(l, e ast.Expr) *ast.CallExpr {
	if c, ok := ast.Unparen(e).(*ast.CallExpr); ok && isBuiltinCall(f.t.info, c, "append") && types.ExprString(c.Args[0]) == types.ExprString(l) {
		return c
	}
	return nil
}

// hasMutex tells if a value of type ty has a sync.Mutex or a sync.RWMutex in
// it: the type, a field or an element of an array.
func hasMutex(ty types.Type) bool {
	if n, ok := types.Unalias(ty).(*types.Named); ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "sync" {
		return n.Obj().Name() == "Mutex" || n.Obj().Name() == "RWMutex"
	}
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		for i := range u.NumFields() {
			if hasMutex(u.Field(i).Type()) {
				return true
			}
		}
	case *types.Array:
		return hasMutex(u.Elem())
	}
	return false
}

// reachesMutex is hasMutex, also through a pointer, a slice or a map.
func reachesMutex(ty types.Type, seen map[types.Type]bool) bool {
	if hasMutex(ty) {
		return true
	}
	if seen[ty] {
		return false
	}
	seen[ty] = true
	switch u := ty.Underlying().(type) {
	case *types.Pointer:
		return reachesMutex(u.Elem(), seen)
	case *types.Slice:
		return reachesMutex(u.Elem(), seen)
	case *types.Array:
		return reachesMutex(u.Elem(), seen)
	case *types.Map:
		return reachesMutex(u.Elem(), seen)
	case *types.Struct:
		for i := range u.NumFields() {
			if reachesMutex(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// sharesMutex tells if a copy of a value of type ty reaches a mutex of the
// value itself, through a pointer, a slice or a map in it.
func sharesMutex(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Array:
		return sharesMutex(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			if sharesMutex(u.Field(i).Type()) {
				return true
			}
		}
		return false
	}
	return reachesMutex(ty, map[types.Type]bool{})
}

// checkMutexCopies records an error for a copy of a mutex in an assignment, a
// literal, a conversion or an argument: in Go the copy of a locked mutex is
// locked (go vet finds a copy too). A call of a builtin function or of the
// standard library that gets a slice or a map of mutexes can copy or overwrite
// them, so it is an error too, but for len, cap, delete and x = append(x, T{…}).
func (f *funcCtx) checkMutexCopies(body *ast.BlockStmt) {
	grows := map[*ast.CallExpr]bool{}
	call := func(c *ast.CallExpr, check func(ast.Expr)) {
		if isBuiltinCall(f.t.info, c, "len") || isBuiltinCall(f.t.info, c, "cap") {
			return
		}
		for _, a := range c.Args {
			check(a)
		}
		_, builtin := f.t.info.Uses[identOf(c.Fun)].(*types.Builtin)
		if fn := f.t.callee(c); !builtin && (fn == nil || fn.Pkg() == nil || !isStdPath(fn.Pkg().Path())) {
			return // a function of the program
		}
		if isBuiltinCall(f.t.info, c, "delete") {
			return // it copies nothing, and a mutex in a map has no address to lock
		}
		for i, a := range c.Args {
			tv := f.t.info.Types[a]
			if !tv.IsValue() || tv.IsNil() || i == 0 && isBuiltinCall(f.t.info, c, "append") && (grows[c] || f.newAt(a, []mutexStep{{kind: '*'}, {kind: 'i'}})) {
				continue
			}
			var elem types.Type
			switch u := tv.Type.Underlying().(type) {
			case *types.Slice:
				elem = u.Elem()
			case *types.Map:
				elem = u.Elem()
			case *types.Pointer:
				elem = u.Elem() // a pointer to an array
				if _, ok := elem.Underlying().(*types.Array); !ok {
					continue
				}
			default:
				continue
			}
			if hasMutex(elem) {
				f.t.errorf(a.Pos(), "a call that gets %s, whose elements have a mutex: it can copy or overwrite a locked one (in Go the copy of a locked mutex is locked, and the model of a mutex has no state; use a slice of pointers, or a loop over the index)", types.ExprString(a))
			}
		}
	}
	check := func(e ast.Expr) {
		switch ast.Unparen(e).(type) {
		case *ast.Ident, *ast.SelectorExpr, *ast.StarExpr, *ast.IndexExpr, *ast.TypeAssertExpr:
		default:
			return // a new value, or the result of a call
		}
		tv := f.t.info.Types[e]
		if !tv.IsValue() {
			return
		}
		ty := tv.Type
		if two, ok := ty.(*types.Tuple); ok { // x, ok := m[k]
			ty = two.At(0).Type()
		}
		if hasMutex(ty) {
			f.t.errorf(e.Pos(), "a copy of %s, which has a mutex (in Go the copy of a locked mutex is locked, and the model of a mutex has no state; use a pointer)", types.ExprString(e))
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false // checkMutexUse looks at its body
		case *ast.AssignStmt:
			for i, e := range n.Rhs {
				if len(n.Lhs) == len(n.Rhs) {
					if c := f.appendTo(n.Lhs[i], e); c != nil {
						grows[c] = true
					}
				}
				if isBlank(n.Lhs[i]) {
					continue
				}
				check(e)
			}
		case *ast.ValueSpec:
			for _, e := range n.Values {
				check(e)
			}
		case *ast.CallExpr:
			call(n, check) // a conversion too
		case *ast.CompositeLit:
			for _, e := range n.Elts {
				if kv, ok := e.(*ast.KeyValueExpr); ok {
					e = kv.Value
				}
				check(e)
			}
		case *ast.CaseClause:
			if v := f.t.info.Implicits[n]; v != nil && hasMutex(v.Type()) { // switch x := v.(type)
				f.t.errorf(n.Pos(), "a copy to %s, which has a mutex (in Go the copy of a locked mutex is locked, and the model of a mutex has no state; use a pointer)", v.Name())
			}
		case *ast.RangeStmt:
			if n.Key != nil && !isBlank(n.Key) && hasMutex(f.t.info.TypeOf(n.Key)) {
				f.t.errorf(n.Key.Pos(), "a copy of a key or a value of %s, which has a mutex (in Go the copy of a locked mutex is locked, and the model of a mutex has no state; use pointers)", types.ExprString(n.X))
			}
			if n.Value != nil && !isBlank(n.Value) && hasMutex(f.t.info.TypeOf(n.Value)) {
				f.t.errorf(n.Value.Pos(), "a copy of an element of %s, which has a mutex (in Go the copy of a locked mutex is locked, and the model of a mutex has no state; use the index)", types.ExprString(n.X))
			}
		}
		return true
	})
}

// mutexMethod gives the name of fn if it is Lock, Unlock, RLock or RUnlock of
// a sync.Mutex or a sync.RWMutex, or "".
func mutexMethod(fn *types.Func) string {
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "sync" {
		return ""
	}
	sig, _ := fn.Type().(*types.Signature)
	if sig == nil || sig.Recv() == nil {
		return ""
	}
	if _, name, _ := sysNamed(sig.Recv().Type()); name != "Mutex" && name != "RWMutex" {
		return ""
	}
	switch fn.Name() {
	case "Lock", "Unlock", "RLock", "RUnlock":
		return fn.Name()
	}
	return ""
}

// mutexOp gives the mutex and the method of a call of Lock, Unlock, RLock or
// RUnlock, or nil. A mutex that has no name is an error.
func (w *mutexWalk) mutexOp(e ast.Expr) (*mutexKey, string) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return nil, ""
	}
	method := mutexMethod(w.f.t.callee(c))
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if method == "" || !ok {
		return nil, ""
	}
	k := &mutexKey{name: types.ExprString(ast.Unparen(sel.X))}
	x := noAddress(sel.X)
	if k.path, ok = w.path(x, &k.index); !ok {
		w.limit(c.Pos(), method+" of the mutex "+k.name+", which can be another mutex each time (the model of a mutex has no state, so go2lean must follow it from its Lock to its Unlock; give the pointer to the struct that has it a name)")
		return nil, ""
	}
	if isPointerType(w.f.t.info.TypeOf(x)) {
		k.path = append(k.path, mutexStep{text: "*", kind: '*'})
	}
	k.id = pathID(k.path)
	if old := w.keys[k.id]; old != nil {
		return old, method
	}
	w.keys[k.id] = k
	return k, method
}

// limit records an error for code in which go2lean cannot follow a mutex, one
// time.
func (w *mutexWalk) limit(at token.Pos, text string) {
	if id := "at " + strconv.Itoa(int(at)); !w.wrong[id] && !w.f.isTrusted() {
		w.wrong[id] = true
		w.f.t.errorf(at, "%s", text)
	}
}

// noAddress gives x for &x, and e for another expression.
func noAddress(e ast.Expr) ast.Expr {
	e = ast.Unparen(e)
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.AND {
		return ast.Unparen(u.X)
	}
	return e
}

// path gives the steps from a variable to e, or ok false if e is not a
// variable, or a field, a pointer or an element of one. index gets the
// paths of the variables and the fields in the indexes.
func (w *mutexWalk) path(e ast.Expr, index *[][]mutexStep) (path []mutexStep, ok bool) {
	info := w.f.t.info
	deref := func(ty types.Type) types.Type {
		if p, isPtr := ty.Underlying().(*types.Pointer); isPtr {
			path = append(path, mutexStep{text: "*", kind: '*'})
			return p.Elem()
		}
		return ty
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if v, isVar := info.ObjectOf(x).(*types.Var); isVar {
			return []mutexStep{{text: varID(v), kind: 'v', v: v}}, true
		}
	case *ast.SelectorExpr:
		s := info.Selections[x]
		if s == nil {
			if v, isVar := info.Uses[x.Sel].(*types.Var); isVar { // a variable of another package
				return []mutexStep{{text: varID(v), kind: 'v', v: v}}, true
			}
			return nil, false
		}
		base := noAddress(x.X)
		if path, ok = w.path(base, index); !ok || s.Kind() != types.FieldVal {
			return nil, false
		}
		ty := info.TypeOf(base)
		for _, i := range s.Index() { // the embedded fields too
			st, isStruct := deref(ty).Underlying().(*types.Struct)
			if !isStruct {
				return nil, false
			}
			path = append(path, mutexStep{text: "." + st.Field(i).Name(), kind: 'f'})
			ty = st.Field(i).Type()
		}
		return path, true
	case *ast.StarExpr:
		base := noAddress(x.X)
		if path, ok = w.path(base, index); ok {
			deref(info.TypeOf(base))
		}
		return path, ok
	case *ast.IndexExpr:
		if path, ok = w.path(x.X, index); !ok {
			return nil, false
		}
		ty := deref(info.TypeOf(x.X))
		if _, isArray := ty.Underlying().(*types.Array); !isArray {
			path = append(path, mutexStep{text: "*", kind: '*'}) // a slice or a map
		}
		if v := info.Types[x.Index].Value; v != nil {
			text := v.ExactString()
			if n := constant.ToInt(v); n.Kind() == constant.Int {
				text = n.ExactString()
			}
			return append(path, mutexStep{text: "[" + text + "]", kind: 'c'}), true
		}
		text, ok := w.indexText(x.Index, index)
		return append(path, mutexStep{text: "[" + text + "]", kind: 'i'}), ok
	}
	return nil, false
}

// indexText names an index that has one value until a variable in it changes:
// a variable or a field, a constant, or an operation, a conversion or the len
// of them.
func (w *mutexWalk) indexText(e ast.Expr, index *[][]mutexStep) (string, bool) {
	if v := w.f.t.info.Types[e].Value; v != nil {
		return v.ExactString(), true
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident, *ast.SelectorExpr:
		if p, ok := w.path(x, index); ok {
			*index = append(*index, p)
			return pathID(p), true
		}
	case *ast.CallExpr:
		if (w.f.t.info.Types[x.Fun].IsType() || isBuiltinCall(w.f.t.info, x, "len")) && len(x.Args) == 1 {
			text, ok := w.indexText(x.Args[0], index)
			return types.ExprString(x.Fun) + "(" + text + ")", ok
		}
	case *ast.BinaryExpr:
		a, ok1 := w.indexText(x.X, index)
		b, ok2 := w.indexText(x.Y, index)
		return "(" + a + x.Op.String() + b + ")", ok1 && ok2
	}
	return "", false
}

// varID names a variable: two variables can have one name.
func varID(v *types.Var) string { return v.Name() + "@" + strconv.Itoa(int(v.Pos())) }

// stmts follows a list of statements and gives the state after them.
func (w *mutexWalk) stmts(list []ast.Stmt, st mutexState) mutexState {
	for _, s := range list {
		if st != nil {
			st = w.stmt(s, st)
		}
	}
	return st
}

// stmt follows a statement from the state st, which it can change.
func (w *mutexWalk) stmt(s ast.Stmt, st mutexState) mutexState {
	switch s := s.(type) {
	case *ast.ExprStmt:
		if k, m := w.mutexOp(s.X); k != nil {
			w.op(s.X.Pos(), k, m, st)
			break
		}
		w.uses(s, st)
		switch w.ends(s.X) {
		case "panic":
			w.atReturn(st, s.Pos(), "a panic")
			return nil
		case "exit":
			return nil
		}
	case *ast.DeferStmt:
		if k, m := w.mutexOp(s.Call); k != nil {
			w.deferOp(s, k, m, st)
		} else {
			w.uses(s, st)
		}
	case *ast.GoStmt, *ast.SendStmt:
		w.uses(s, st)
	case *ast.DeclStmt:
		w.uses(s, st)
		if g, ok := s.Decl.(*ast.GenDecl); ok {
			for _, spec := range g.Specs {
				if v, ok := spec.(*ast.ValueSpec); ok {
					for i, id := range v.Names {
						w.assign(id, valueAt(v.Values, i, len(v.Names)), len(v.Values) == 0, st)
					}
				}
			}
		}
	case *ast.AssignStmt:
		w.uses(s, st)
		for i, l := range s.Lhs {
			w.assign(l, valueAt(s.Rhs, i, len(s.Lhs)), false, st)
		}
	case *ast.IncDecStmt:
		w.uses(s, st)
		w.assign(s.X, nil, false, st)
	case *ast.ReturnStmt:
		w.uses(s, st)
		w.atReturn(st, s.Pos(), "a return")
		return nil
	case *ast.BranchStmt:
		return w.jump(s, st)
	case *ast.BlockStmt:
		return w.stmts(s.List, st)
	case *ast.LabeledStmt:
		return w.stmt(s.Stmt, st)
	case *ast.IfStmt:
		st = w.init(s.Init, st)
		w.uses(s.Cond, st)
		then := w.stmts(s.Body.List, st.clone())
		if s.Else != nil {
			st = w.stmt(s.Else, st)
		}
		return w.merge(then, st)
	case *ast.ForStmt:
		st = w.init(s.Init, st)
		cond := func(st mutexState) {
			if s.Cond != nil {
				w.uses(s.Cond, st)
			}
		}
		return w.loop(st, s.Cond == nil, cond, func(st mutexState) mutexState { return w.stmts(s.Body.List, st) },
			func(st mutexState) mutexState { return w.init(s.Post, st) })
	case *ast.RangeStmt:
		if s.Value != nil && !isBlank(s.Value) || !w.named(s.X) {
			w.uses(s.X, st)
		}
		return w.loop(st, false, func(mutexState) {}, func(st mutexState) mutexState {
			if s.Key != nil {
				w.assign(s.Key, nil, false, st)
			}
			if s.Value != nil {
				w.assign(s.Value, &ast.IndexExpr{X: s.X}, false, st)
			}
			return w.stmts(s.Body.List, st)
		}, nil)
	case *ast.SwitchStmt:
		st = w.init(s.Init, st)
		if s.Tag != nil {
			w.uses(s.Tag, st)
		}
		return w.clauses(s.Body, st, false)
	case *ast.TypeSwitchStmt:
		st = w.init(s.Init, st)
		w.uses(s.Assign, st)
		return w.clauses(s.Body, st, false)
	case *ast.SelectStmt:
		return w.clauses(s.Body, st, true)
	}
	return st
}

// ends tells if a call ends the function: "panic" for a panic, which runs the
// deferred calls, "exit" for the end of the process, or "".
func (w *mutexWalk) ends(e ast.Expr) string {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return ""
	}
	if isBuiltinCall(w.f.t.info, c, "panic") {
		return "panic"
	}
	if fn := w.f.t.callee(c); fn != nil && fn.Pkg() != nil {
		switch fn.FullName() {
		case "os.Exit", "log.Fatal", "log.Fatalf", "log.Fatalln":
			return "exit"
		}
	}
	return ""
}

// init follows the init or the post statement of an if, a for or a switch.
func (w *mutexWalk) init(s ast.Stmt, st mutexState) mutexState {
	if s == nil || st == nil {
		return st
	}
	return w.stmt(s, st)
}

// jump follows a break, a continue or a fallthrough: no path goes on after it,
// but for the fallthrough, the last statement of its case. lowerJumps writes a
// goto, and a break and a continue with a label, as variables and conditions.
func (w *mutexWalk) jump(s *ast.BranchStmt, st mutexState) mutexState {
	if s.Tok == token.FALLTHROUGH {
		return st
	}
	if s.Tok == token.GOTO || s.Label != nil {
		if len(w.keys) > 0 {
			w.limit(s.Pos(), "a jump to a label in a function that uses a mutex")
		}
		return nil
	}
	for _, t := range slices.Backward(w.targets) {
		if s.Tok == token.CONTINUE && !t.loop {
			continue
		}
		if s.Tok == token.BREAK {
			t.brk = w.merge(t.brk, st)
		} else {
			t.cont = w.merge(t.cont, st)
		}
		break
	}
	return nil
}

// valueAt gives the value of the variable i of n, or nil if one call gives them
// all.
func valueAt(values []ast.Expr, i, n int) ast.Expr {
	if len(values) != n {
		return nil
	}
	return values[i]
}

// named tells if path gives a name to e.
func (w *mutexWalk) named(e ast.Expr) bool {
	var index [][]mutexStep
	_, ok := w.path(e, &index)
	return ok
}

// assign follows a write of the value e (nil if it is not known, or zero) to the
// variable, the field or the element l.
func (w *mutexWalk) assign(l, e ast.Expr, zero bool, st mutexState) {
	var index [][]mutexStep
	to, ok := w.path(l, &index)
	if !ok || isBlank(l) {
		return
	}
	ident, isIdent := l.(*ast.Ident)
	isNew := isIdent && w.f.t.info.Defs[ident] != nil
	w.write(l.Pos(), types.ExprString(l), to, isNew, e, zero, st)
}

// write follows a write of e to the path to: a mutex in it is another one, and
// an expression of a mutex that uses the path can name another mutex after it.
// isNew tells that the path is a new variable.
func (w *mutexWalk) write(at token.Pos, name string, to []mutexStep, isNew bool, e ast.Expr, zero bool, st mutexState) {
	begins := func(path []mutexStep) bool {
		return len(to) <= len(path) && slices.EqualFunc(to, path[:len(to)], mutexStep.mayBe)
	}
	for _, id := range slices.Sorted(maps.Keys(w.keys)) {
		k := w.keys[id]
		in := begins(k.path)
		if !in && !slices.ContainsFunc(k.index, begins) {
			continue
		}
		var rest []mutexStep
		if in {
			rest = k.path[len(to):]
		}
		value := in && !slices.ContainsFunc(rest, func(s mutexStep) bool { return s.kind == '*' })
		fresh := map[mutexCase]bool{{start: lockNew, now: lockFree}: true}
		isFresh := in && (zero || e != nil && w.f.newAt(e, rest))
		if isNew && in && (isFresh || value) {
			st[id] = fresh // a new mutex, which no deferred call uses
			if !isFresh {
				st[id] = starts()
			}
			continue
		}
		same := in && pathID(to) == pathID(k.path[:len(to)])
		if value { // the mutex is a part of the path
			cases := map[mutexCase]bool{}
			for c := range w.cases(st, id) {
				if !same {
					cases[c] = true // perhaps another element
				}
				c.now = lockFree
				cases[c] = true
			}
			st[id] = cases
			continue
		}
		// The expression can name another mutex after the write, or the same one.
		for c := range w.cases(st, id) {
			_, dropped := w.dropped[id][c.start]
			if !dropped && !w.wrong[id] && c.used() {
				w.wrong[id] = true
				w.f.t.errorf(at, "a write of %s, so that %s can name another mutex, after a call or a defer of a method of the mutex that it names here (the model of a mutex has no state, and go2lean does not follow the two mutexes; use another variable, or unlock the mutex first)", name, k.name)
			}
		}
		if !in {
			continue
		}
		cases := starts()
		if isFresh {
			cases = fresh
		}
		if grows := w.grows(e, to); grows && w.f.newLast(e, to, rest) {
			cases = fresh
		} else if !same || grows {
			maps.Copy(cases, w.cases(st, id)) // or the old mutex
		}
		st[id] = cases
	}
}

// grows tells if e is append(x, …) for the x with the path to.
func (w *mutexWalk) grows(e ast.Expr, to []mutexStep) bool {
	if e == nil {
		return false
	}
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || !isBuiltinCall(w.f.t.info, c, "append") {
		return false
	}
	var index [][]mutexStep
	base, ok := w.path(c.Args[0], &index)
	return ok && pathID(base) == pathID(to)
}

// newLast tells if the append e to the slice with the path to makes a new mutex
// at the end of the path rest from the slice: x[len(x)-1].
func (f *funcCtx) newLast(e ast.Expr, to, rest []mutexStep) bool {
	c := ast.Unparen(e).(*ast.CallExpr)
	return len(c.Args) > 1 && !c.Ellipsis.IsValid() && len(rest) > 1 &&
		rest[1].text == "[(len("+pathID(to)+")-1)]" && f.newAt(c.Args[len(c.Args)-1], rest[2:])
}

// loop follows the body of a loop until one more run of it gives no new case.
// It runs any number of times.
func (w *mutexWalk) loop(st mutexState, forever bool, cond func(mutexState), body, post func(mutexState) mutexState) mutexState {
	t := &jumpFrame{loop: true}
	w.targets = append(w.targets, t)
	defer func() { w.targets = w.targets[:len(w.targets)-1] }()
	for {
		cond(st)
		end := w.merge(body(st.clone()), t.cont.clone())
		if post != nil {
			end = post(end)
		}
		next := w.merge(st, end)
		if equalStates(next, st) {
			break
		}
		st = next
	}
	if forever {
		return t.brk
	}
	return w.merge(st, t.brk)
}

// clauses follows the cases of a switch or a select: one of them runs, or none
// if there is no default (a select waits for one).
func (w *mutexWalk) clauses(body *ast.BlockStmt, st mutexState, hasDefault bool) mutexState {
	t := &jumpFrame{}
	w.targets = append(w.targets, t)
	defer func() { w.targets = w.targets[:len(w.targets)-1] }()
	for _, c := range body.List {
		if c, ok := c.(*ast.CaseClause); ok {
			for _, e := range c.List {
				w.uses(e, st)
			}
		}
	}
	var out, prev mutexState
	for _, c := range body.List {
		var list []ast.Stmt
		in := w.merge(st.clone(), prev)
		switch c := c.(type) {
		case *ast.CaseClause:
			list = c.Body
			hasDefault = hasDefault || c.List == nil
		case *ast.CommClause:
			list = c.Body
			in = w.init(c.Comm, in)
		}
		res := w.stmts(list, in)
		prev = nil
		if len(list) > 0 {
			if b, ok := list[len(list)-1].(*ast.BranchStmt); ok && b.Tok == token.FALLTHROUGH {
				prev = res
				continue
			}
		}
		out = w.merge(out, res)
	}
	if !hasDefault {
		out = w.merge(out, st)
	}
	return w.merge(out, t.brk)
}

// step gives each case of the mutex to next, which gives the case after a call
// or why the call is a misuse. It drops the start states with a misuse. If no
// start is left, bad is true, and c, why and paths explain it: paths tells if
// the mutex has another state on another path to this point.
func (w *mutexWalk) step(at token.Pos, k *mutexKey, st mutexState, next func(mutexCase) (mutexCase, string)) (c mutexCase, why string, paths, bad bool) {
	if w.wrong[k.id] {
		return
	}
	dropped := w.dropped[k.id]
	if dropped == nil {
		dropped = map[lockState]token.Pos{}
		w.dropped[k.id] = dropped
	}
	in := maps.Clone(w.cases(st, k.id))
	maps.DeleteFunc(in, func(c mutexCase, _ bool) bool { _, ok := dropped[c.start]; return ok })
	out, isNew := map[mutexCase]bool{}, false
	for _, from := range slices.SortedFunc(maps.Keys(in), mutexCase.compare) {
		to, reason := next(from)
		if reason == "" {
			out[to] = true
			continue
		}
		if why == "" || c.fromCaller() && !from.fromCaller() {
			c, why = from, reason
		}
		if from.start == lockNew {
			isNew = true // no other start can be right
		} else if _, ok := dropped[from.start]; !ok {
			dropped[from.start] = at
		}
	}
	maps.DeleteFunc(out, func(c mutexCase, _ bool) bool { _, ok := dropped[c.start]; return ok })
	st[k.id] = out
	if why == "" {
		return
	}
	for _, s := range startStates {
		if _, ok := dropped[s]; !ok && !isNew {
			return
		}
	}
	for o := range in {
		paths = paths || o.start == c.start && o != c
	}
	w.wrong[k.id] = true
	return c, why, paths, true
}

// fromCaller tells if the mutex has a lock that a caller made, and no other.
func (c mutexCase) fromCaller() bool { return c.start != lockFree && c.now == c.start }

// compare orders the cases, with the free start first.
func (c mutexCase) compare(o mutexCase) int {
	rank := func(s lockState) int { return slices.Index(startStates, s) }
	if d := rank(c.start) - rank(o.start); d != 0 {
		return d
	}
	if d := int(c.now) - int(o.now); d != 0 {
		return d
	}
	if d := strings.Compare(c.deferred, o.deferred); d != 0 || c.escaped == o.escaped {
		return d
	}
	if c.escaped {
		return 1
	}
	return -1
}

// op follows a call of a method of a mutex.
func (w *mutexWalk) op(at token.Pos, k *mutexKey, method string, st mutexState) {
	w.sameMutex(at, k, method, st)
	c, _, paths, bad := w.step(at, k, st, func(c mutexCase) (mutexCase, string) {
		next, why := c.now.after(method)
		if method == "RLock" && c.start > lockFree && c.now > lockFree {
			// Package sync does not permit it: with a Lock that waits between
			// the two, the goroutine waits for itself.
			why = "a caller read-locked it"
		}
		c.now = next
		return c, why
	})
	if !bad {
		w.mayPanic(at, st)
		return
	}
	t := w.f.t
	if why := w.otherPath(k, c); why != "" {
		t.errorf(at, "%s %s of %s, %s (in Go a wrong call is a fatal error that ends the program, or a deadlock; the model of a mutex has no state)", article(method), method, k.name, why)
		return
	}
	where := ""
	if paths {
		where = " on a path to this line"
	}
	const deadlock, noState = "in Go the goroutine waits for itself forever: a deadlock", "the model of a mutex has no state"
	switch {
	case method == "Lock" && c.now == lockHeld:
		t.errorf(at, "a second Lock of %s, which this function locked%s (%s; %s)", k.name, where, deadlock, noState)
	case method == "Lock":
		t.errorf(at, "a Lock of %s, which this function read-locked%s (%s; %s)", k.name, where, deadlock, noState)
	case method == "RLock":
		t.errorf(at, "an RLock of %s, which this function locked%s (%s; %s)", k.name, where, deadlock, noState)
	case method == "Unlock" && c.now == lockFree:
		t.errorf(at, "an Unlock of %s, which this function unlocked or never locked%s (in Go a fatal error ends the program: unlock of unlocked mutex; %s)", k.name, where, noState)
	case method == "Unlock":
		t.errorf(at, "an Unlock of %s, which this function read-locked%s (in Go a fatal error ends the program: Unlock of unlocked RWMutex; use RUnlock)", k.name, where)
	case c.now == lockFree:
		t.errorf(at, "an RUnlock of %s, which this function unlocked or never locked%s (in Go a fatal error ends the program: RUnlock of unlocked RWMutex; %s)", k.name, where, noState)
	case c.now == lockHeld:
		t.errorf(at, "an RUnlock of %s, which this function locked%s (in Go a fatal error ends the program: RUnlock of unlocked RWMutex; use Unlock)", k.name, where)
	default:
		t.errorf(at, "an RUnlock of %s, which this function read-locked more than %d times (go2lean does not count more read locks, and %s)", k.name, lockMaxRead, noState)
	}
}

func article(method string) string {
	if method == "Lock" {
		return "a"
	}
	return "an"
}

// otherPath gives the text of an error for a misuse in a state that a caller
// would have to give the mutex, or "" if the function gave it that state.
func (w *mutexWalk) otherPath(k *mutexKey, c mutexCase) string {
	if !c.fromCaller() {
		return ""
	}
	return "but line " + strconv.Itoa(w.f.t.fset.Position(w.dropped[k.id][lockFree]).Line) + " is wrong if no one holds the mutex when the function starts, and this line is wrong if a caller holds it"
}

// sameMutex records an error for a call of a method of xs[i].mu while the
// function holds xs[j].mu, or changed it: i and j can be equal.
func (w *mutexWalk) sameMutex(at token.Pos, k *mutexKey, method string, st mutexState) {
	for _, id := range slices.Sorted(maps.Keys(st)) {
		o := w.keys[id]
		if id == k.id || w.wrong[id] || w.wrong[k.id] || len(o.path) != len(k.path) || !slices.EqualFunc(o.path, k.path, mutexStep.mayBe) {
			continue
		}
		for c := range st[id] {
			if c.used() {
				w.wrong[k.id] = true
				w.f.t.errorf(at, "%s %s of %s after a call of a method of %s, which can be the same mutex (in Go a second Lock or Unlock is a deadlock or a fatal error; the model of a mutex has no state)", article(method), method, k.name, o.name)
				break
			}
		}
	}
}

// deferOp adds a deferred call to the cases of the mutex.
func (w *mutexWalk) deferOp(at *ast.DeferStmt, k *mutexKey, method string, st mutexState) {
	if slices.ContainsFunc(w.targets, func(t *jumpFrame) bool { return t.loop }) {
		return // deferStmt gives the error for a defer in a loop
	}
	w.sameMutex(at.Pos(), k, method, st)
	_, _, _, bad := w.step(at.Pos(), k, st, func(c mutexCase) (mutexCase, string) {
		if method == "Unlock" && strings.HasSuffix(c.deferred, " Unlock") {
			return c, "a second deferred Unlock"
		}
		c.deferred += " " + method
		return c, ""
	})
	if bad {
		w.f.t.errorf(at.Pos(), "a second deferred Unlock of %s (in Go the two run at the return, and the second is a fatal error that ends the program: unlock of unlocked mutex; the model of a mutex has no state)", k.name)
		return
	}
	w.mayPanic(at.Pos(), st)
}

// mayPanic checks the deferred calls at a point where a later panic would run
// them, if a contract can say what is true after the panic.
func (w *mutexWalk) mayPanic(at token.Pos, st mutexState) {
	if w.catches {
		w.atReturn(st, at, "a place that a later panic can leave, and")
	}
}

// atReturn runs the deferred calls of each case at a return or a panic, the
// last call first.
func (w *mutexWalk) atReturn(st mutexState, at token.Pos, what string) {
	for _, id := range slices.Sorted(maps.Keys(st)) {
		k, call := w.keys[id], map[mutexCase]string{}
		c, why, paths, bad := w.step(at, k, st, func(c mutexCase) (mutexCase, string) {
			now := c.now
			for _, m := range slices.Backward(strings.Fields(c.deferred)) {
				var why string
				if now, why = now.after(m); why != "" {
					call[c] = m
					return c, why
				}
			}
			return c, ""
		})
		if !bad {
			continue
		}
		if other := w.otherPath(k, c); other != "" {
			why = other
		} else if paths {
			why += ", on a path to this line"
		}
		end := "a fatal error ends the program"
		if strings.HasSuffix(call[c], "Lock") && !strings.HasSuffix(call[c], "Unlock") {
			end = "the goroutine waits forever"
		}
		w.f.t.errorf(at, "%s where the deferred %s of %s runs, but %s (in Go %s; the model of a mutex has no state)", what, call[c], k.name, strings.TrimPrefix(why, "but "), end)
	}
}
