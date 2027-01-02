package translate

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"sync"
)

// Waits that go2lean cannot rule out in the code that a //lean:trusted function runs (issue
// #1183).
//
// To wait for another goroutine, a function needs something that the two share: a mutex, a
// channel, a context, or a function value or an interface that has one. It makes it itself, gets
// it from its caller, or takes it out of a package-level variable. acquiresHere sees a use of what
// comes from a caller. canWait asks for less in the third case: each use of a package-level
// variable that can hold such a thing counts, and go2lean does not ask what the body does with
// it. This holds for the trusted function and for each function that it can call.

// canWait says why code that fn runs can wait for something that comes from a package-level
// variable, or is "".
func (t *translator) canWait(fn *types.Func) string { return t.canWaitIf(fn, t.programLoadsWords()) }

// canWaitIf is canWait. words tells if the program uses a function such as atomic.LoadInt32: a package
// can have the word, and one that imports it can wait for it.
func (t *translator) canWaitIf(fn *types.Func, words bool) string {
	fn = fn.Origin()
	if fn.Pkg() != t.pkg {
		why, known := t.depFactsOf(fn.Pkg()).waits[words][funcKey(fn)]
		if !known {
			return "go2lean cannot read " + fn.Pkg().Path()
		}
		return why
	}
	waiting := t.waiting[words]
	if waiting == nil {
		waiting = map[*types.Func]string{}
		if t.waiting == nil {
			t.waiting = map[bool]map[*types.Func]string{}
		}
		t.waiting[words] = waiting
		calls := map[*types.Func][]*types.Func{}
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if fd.Body == nil {
				return
			}
			waiting[fn] = t.canWaitHere(fd, fn, words)
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				for _, g := range t.calledBy(n) {
					if g.Pkg() == t.pkg {
						calls[fn] = append(calls[fn], g)
					} else if why := t.canWaitIf(g, words); why != "" && waiting[fn] == "" {
						waiting[fn] = why
					}
				}
				return true
			})
		})
		for changed := true; changed; {
			changed = false
			t.eachFunc(func(_ *ast.FuncDecl, fn *types.Func) {
				for _, g := range calls[fn] {
					if waiting[fn] == "" && waiting[g] != "" {
						waiting[fn], changed = waiting[g], true
					}
				}
			})
		}
	}
	return waiting[fn]
}

// canWaitHere is canWait for the body of fd itself.
func (t *translator) canWaitHere(fd *ast.FuncDecl, fn *types.Func, words bool) (why string) {
	var stack []ast.Node
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		id, ok := n.(*ast.Ident)
		if !ok || why != "" {
			return true
		}
		if v, ok := t.info.Uses[id].(*types.Var); ok && !v.IsField() && isGlobalVar(v) && t.takesSync(v, stack, words) {
			why = fn.Name() + " uses the package-level variable " + v.Name() + ", which can hold a mutex, a channel, a context or a function"
		}
		return true
	})
	return why
}

// takesSync tells if the use of the package-level variable v at the end of the stack takes
// something out of it that code can wait for.
func (t *translator) takesSync(v *types.Var, stack []ast.Node, words bool) bool {
	place, parent := t.wholePlace(stack)
	if parent == nil {
		return true
	}
	var call ast.Node // the parent of a method
	if i := slices.Index(stack, parent); i > 0 {
		call = stack[i-1]
	}
	ty := t.typeOf(place)
	if ty == nil {
		return true
	}
	if sel, ok := place.(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil {
		if path, _, _ := sysNamed(t.typeOf(sel.X)); path == "time" {
			return false // the C of a time.Timer
		}
	}
	switch p := parent.(type) {
	case *ast.SelectorExpr: // a method
		if path, _, _ := sysNamed(ty); path == "sync" || path == "sync/atomic" {
			// acquiresHere looks at a Lock or a Load. A value that other code gets with
			// cur.Store(&c) is one that it can use, and mu.RLocker() is the mutex.
			c, ok := call.(*ast.CallExpr)
			return !ok || c.Fun != ast.Expr(p) || p.Sel.Name == "RLocker" || slices.ContainsFunc(c.Args, func(a ast.Expr) bool {
				return t.typeOf(a) != nil && t.holdsShared(t.typeOf(a), words)
			})
		}
	case *ast.AssignStmt:
		if i := slices.Index(p.Lhs, place); p.Tok == token.ASSIGN && i >= 0 && len(p.Lhs) == len(p.Rhs) && isNil(t.info, p.Rhs[i]) {
			return false // another value is one that other code can then use too
		}
	case *ast.BinaryExpr:
		if isNil(t.info, p.X) || isNil(t.info, p.Y) {
			return false
		}
	case *ast.CallExpr:
		if place != p.Fun && (isBuiltinCall(t.info, p, "len") || isBuiltinCall(t.info, p, "cap")) {
			return false
		}
	}
	if place == stack[len(stack)-1] {
		if t.isKnownFunc(v) {
			return false
		}
		if tys, ok := t.valueTypes(v); ok && types.IsInterface(ty) {
			return slices.ContainsFunc(tys, func(ty types.Type) bool { return t.holdsShared(ty, words) })
		}
	}
	if t.holdsShared(ty, words) {
		return true
	}
	// The address of a word (p := &s.ready), other than for atomic.StoreInt32(&s.ready, 1).
	// acquiresHere looks at atomic.LoadInt32(&s.ready).
	switch p := parent.(type) {
	case *ast.UnaryExpr:
		if c, ok := call.(*ast.CallExpr); ok && p.Op == token.AND {
			if fn := t.callee(c); fn != nil && pathOf(fn) == "sync/atomic" {
				return false
			}
		}
		return p.Op == token.AND && t.holdsShared(types.NewPointer(ty), words)
	case *ast.SliceExpr:
		return t.holdsShared(types.NewPointer(ty), words)
	case *ast.SelectorExpr: // a method with a pointer receiver
		return t.holdsShared(types.NewPointer(ty), words)
	}
	return false
}

// holdsShared is holdsSync, with words also for a pointer to a word that a function of sync/atomic
// can use.
func (t *translator) holdsShared(ty types.Type, words bool) bool {
	return t.holdsSync(ty) || words && holdsWord(ty)
}

// programLoadsWords is loadsWords for the package and the ones that it imports.

func (t *translator) programLoadsWords() bool {
	return t.loadsWords() || slices.ContainsFunc(t.programImports(), func(p *types.Package) bool { return t.isDep(p) && t.depFactsOf(p).loadsWords })
}

// loadsWords tells if the package uses a function of sync/atomic that acquires, such as
// atomic.LoadInt32.
func (t *translator) loadsWords() bool {
	const yes, no = 1, 2
	if t.wordLoads == 0 {
		t.wordLoads = no
		for _, o := range t.usesInCode() {
			if fn, ok := o.(*types.Func); ok && pathOf(fn) == "sync/atomic" && fn.Type().(*types.Signature).Recv() == nil {
				if does, _ := acquireFunc(fn); does {
					t.wordLoads = yes
				}
			}
		}
	}
	return t.wordLoads == yes
}

// isKnownFunc tells if v is a variable like var now = time.Now, which always holds this function
// of the library.
func (t *translator) isKnownFunc(v *types.Var) bool {
	if v.Pkg() != t.pkg || v.Exported() {
		return false
	}
	known := false
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.ValueSpec:
				for i, id := range n.Names {
					if t.info.Defs[id] == v && len(n.Values) == len(n.Names) {
						if sel, ok := ast.Unparen(n.Values[i]).(*ast.SelectorExpr); ok && t.info.Selections[sel] == nil {
							fn, ok := t.info.Uses[sel.Sel].(*types.Func)
							known = ok && !t.ofProgram(fn.Pkg()) && fn.Pkg().Path() != "sync/atomic"
						}
					}
				}
			}
			return true
		})
	}
	return known && !t.isChanged(v)
}

// isChanged tells if a statement can change the package-level variable v of the package.
func (t *translator) isChanged(v *types.Var) (changed bool) {
	is := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && t.info.Uses[id] == v
	}
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.AssignStmt:
				changed = changed || slices.ContainsFunc(n.Lhs, is)
			case *ast.RangeStmt:
				changed = changed || n.Key != nil && is(n.Key) || n.Value != nil && is(n.Value)
			case *ast.UnaryExpr:
				changed = changed || n.Op == token.AND && is(n.X)
			}
			return true
		})
	}
	return changed
}

// hasOwnMethods tells if the interface has only methods that no other package can declare. With one
// that is exported, another package can embed a type of this one, and declare that method itself.
func hasOwnMethods(i *types.Interface) bool {
	for m := range i.Methods() {
		if m.Exported() {
			return false
		}
	}
	return i.NumMethods() > 0
}

// valueTypes gives the types of the values that the statements of the package give to its variable v,
// if go2lean sees each value and none of them is an interface.
func (t *translator) valueTypes(v *types.Var) (tys []types.Type, all bool) {
	if v.Pkg() != t.pkg || v.Exported() {
		return nil, false
	}
	all = true
	is := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && t.info.ObjectOf(id) == v
	}
	add := func(lhs, rhs []ast.Expr) {
		for i, l := range lhs {
			if !is(l) {
				continue
			}
			if len(lhs) != len(rhs) {
				all = false
			} else if !isNil(t.info, rhs[i]) {
				ty := t.typeOf(rhs[i])
				all = all && ty != nil && !types.IsInterface(ty)
				tys = append(tys, ty)
			}
		}
	}
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.ValueSpec:
				if len(n.Values) > 0 {
					names := make([]ast.Expr, len(n.Names))
					for i, id := range n.Names {
						names[i] = id
					}
					add(names, n.Values)
				}
			case *ast.AssignStmt:
				add(n.Lhs, n.Rhs)
			case *ast.RangeStmt:
				all = all && !(n.Key != nil && is(n.Key)) && !(n.Value != nil && is(n.Value))
			case *ast.UnaryExpr:
				all = all && !(n.Op == token.AND && is(n.X))
			}
			return true
		})
	}
	return tys, all
}

func (t *translator) ofProgram(p *types.Package) bool {
	return p == t.pkg || t.isDep(p)
}

// hasCode tells if go2lean reads the bodies of p for a wait: a package of the program, or of another
// module.
func (t *translator) hasCode(p *types.Package) bool {
	return t.ofProgram(p) || t.otherModule(p)
}

// holdsSync tells if a value of the type can hold something that code can wait for. It does not look
// into a type of another module.
func (t *translator) holdsSync(ty types.Type) bool { return t.holdsSyncIn(ty, t.ofProgram, true) }

// holdsSyncIn is holdsSync. It looks into the types of the packages for which reads holds, and with
// errs into the values that an error can have.
func (t *translator) holdsSyncIn(ty types.Type, reads func(*types.Package) bool, errs bool) bool {
	seen := map[types.Type]bool{}
	var holds func(ty types.Type) bool
	holds = func(ty types.Type) bool {
		ty = types.Unalias(ty)
		if ty == nil || seen[ty] {
			return false
		}
		seen[ty] = true
		n, ok := ty.(*types.Named)
		library := ok && !reads(n.Obj().Pkg()) // also error, with no package
		if library {
			// Another type of the library: docs/subset.md says what go2lean does not see.
			if _, isFunc := ty.Underlying().(*types.Signature); isFunc {
				return true
			}
			switch path, name, _ := sysNamed(ty); path {
			case "sync", "sync/atomic":
				return true
			case "context":
				return name == "Context"
			case "container/list", "container/ring":
				return true // an any
			case "io":
				if name == "PipeReader" || name == "PipeWriter" {
					return true
				}
			}
			for a := range n.TypeArgs().Types() {
				if holds(a) {
					return true
				}
			}
			if !types.IsInterface(ty) {
				return false
			}
		}
		switch u := ty.Underlying().(type) {
		case *types.Pointer:
			return holds(u.Elem())
		case *types.Slice:
			return holds(u.Elem())
		case *types.Array:
			return holds(u.Elem())
		case *types.Map:
			return holds(u.Key()) || holds(u.Elem())
		case *types.Chan, *types.Signature, *types.TypeParam:
			return true
		case *types.Basic:
			return u.Kind() == types.UnsafePointer // atomic.StorePointer(&r.p, unsafe.Pointer(w))
		case *types.Struct:
			for f := range u.Fields() {
				if holds(f.Type()) {
					return true
				}
			}
		case *types.Tuple: // v, ok := m[k]
			for v := range u.Variables() {
				if holds(v.Type()) {
					return true
				}
			}
		case *types.Interface:
			// Another package can put a type of its own in it, except in an error, where go2lean
			// looks at the types that it knows.
			if path, name, _ := sysNamed(ty); path == "reflect" && name == "Type" {
				return false
			}
			if !isError(ty) && !hasOwnMethods(u) {
				return true
			}
			if isError(ty) && !errs {
				return false
			}
			for m := range u.Methods() {
				if !library && t.syncMethod(u, m.Name()) {
					return true
				}
				// A type of the program with the method can be in it.
				for _, g := range t.namedMethods(m.Name()) {
					if holds(g.Type().(*types.Signature).Recv().Type()) {
						return true
					}
				}
			}
		}
		return false
	}
	return holds(ty)
}

// syncDecls has the methods of the types of the library that acquire, as interfaces: a value of
// such a type can be in an interface of a package that does not import the type. An io.PipeReader
// is not here: each io.Reader can be one, and docs/subset.md says so.
const syncDecls = `package p

type (
	Mutex interface { Lock(); TryLock() bool; Unlock() }
	RWMutex interface { Lock(); TryLock() bool; Unlock(); RLock(); TryRLock() bool; RUnlock() }
	WaitGroup interface { Add(int); Done(); Go(func()); Wait() }
	Group interface { Go(func() error); TryGo(func() error) bool; SetLimit(int); Wait() error }
	Cond interface { Wait(); Signal(); Broadcast() }
	Once interface { Do(func()) }
	Pool interface { Get() any; Put(any) }
	Map interface {
		Load(any) (any, bool); Store(any, any); LoadOrStore(any, any) (any, bool)
		LoadAndDelete(any) (any, bool); Delete(any); Swap(any, any) (any, bool)
		CompareAndSwap(any, any, any) bool; CompareAndDelete(any, any) bool
		Range(func(any, any) bool); Clear()
	}
	Bool interface { Load() bool; Store(bool); Swap(bool) bool; CompareAndSwap(bool, bool) bool }
	Value interface { Load() any; Store(any); Swap(any) any; CompareAndSwap(any, any) bool }
	Integer[T any] interface {
		Load() T; Store(T); Swap(T) T; CompareAndSwap(T, T) bool; Add(T) T; And(T) T; Or(T) T
	}
	Int32 = Integer[int32]
	Int64 = Integer[int64]
	Uint32 = Integer[uint32]
	Uint64 = Integer[uint64]
	Uintptr = Integer[uintptr]
	Pointer[T any] interface { Load() *T; Store(*T); Swap(*T) *T; CompareAndSwap(*T, *T) bool }
	Context interface { Done() <-chan struct{}; Err() error; Value(any) any }
)
`

// syncReleases has the methods of syncDecls that do not acquire.
var syncReleases = []string{"Unlock", "RUnlock", "Add", "Done", "Go", "TryGo", "SetLimit", "Signal", "Broadcast", "Put", "Store", "Delete", "Clear", "Value"}

var syncScope = sync.OnceValue(func() *types.Scope {
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "sync.go", syncDecls, 0)
	if err != nil {
		panic(err)
	}
	p, err := (&types.Config{}).Check("p", fset, []*ast.File{f}, nil)
	if err != nil {
		panic(err)
	}
	return p.Scope()
})

// syncMethod tells if the method name of the interface i can be one that acquires: of a type of
// syncDecls, or of a type of the program that embeds a type of the library.
func (t *translator) syncMethod(i *types.Interface, name string) bool {
	if !slices.Contains(syncReleases, name) {
		for _, n := range syncScope().Names() {
			ty := syncScope().Lookup(n).Type()
			if tn, ok := ty.(*types.Named); ok && tn.TypeParams().Len() > 0 && n == "Integer" {
				continue // Int32 and the others
			}
			if syncHas(ty, i, name) {
				return true
			}
		}
	}
	for _, p := range append(t.programImports(), t.pkg) {
		for _, n := range p.Scope().Names() {
			tn, ok := p.Scope().Lookup(n).(*types.TypeName)
			if !ok || tn.IsAlias() || types.IsInterface(tn.Type()) {
				continue
			}
			o, _, _ := types.LookupFieldOrMethod(types.NewPointer(tn.Type()), true, p, name)
			if m, ok := o.(*types.Func); ok && !t.ofProgram(m.Pkg()) {
				if does, _ := acquireFunc(m); does {
					return true
				}
			}
		}
	}
	return false
}

// syncHas tells if the type ty of syncDecls has the method name, and each one of i.
func syncHas(ty types.Type, i *types.Interface, name string) bool {
	if o, _, _ := types.LookupFieldOrMethod(ty, true, nil, name); o == nil {
		return false
	}
	var ptr types.Type // of a Pointer
	for m := range i.Methods() {
		if m.Name() == "Deadline" {
			continue // of a Context
		}
		o, _, _ := types.LookupFieldOrMethod(ty, true, nil, m.Name())
		if o == nil {
			return false
		}
		a, b := o.Type().(*types.Signature), m.Type().(*types.Signature)
		if tn, ok := ty.(*types.Named); ok && tn.TypeParams().Len() > 0 {
			// Any type of a pointer will do, the same one in each method.
			for _, l := range [][2]*types.Tuple{{a.Params(), b.Params()}, {a.Results(), b.Results()}} {
				if l[0].Len() != l[1].Len() {
					return false
				}
				for k := range l[0].Len() {
					x, y := l[0].At(k).Type(), l[1].At(k).Type()
					if _, isPtr := x.(*types.Pointer); isPtr {
						if _, ok := y.Underlying().(*types.Pointer); !ok || ptr != nil && !types.Identical(ptr, y) {
							return false
						}
						ptr = y
					} else if !types.Identical(x, y) {
						return false
					}
				}
			}
		} else if !types.Identical(a, b) {
			return false
		}
	}
	return true
}

// acquireMethod is acquireFunc for fn, also for a method of an interface of the program that a type
// of the library with a lock can have.
func (t *translator) acquireMethod(fn *types.Func) (does, guards bool) {
	if does, guards := acquireFunc(fn); does {
		return does, guards
	}
	if r := fn.Type().(*types.Signature).Recv(); r != nil && t.ofProgram(fn.Pkg()) {
		if i, ok := r.Type().Underlying().(*types.Interface); ok {
			return t.syncMethod(i, fn.Name()), false
		}
	}
	return false, false
}

// acquiresGiven tells what the function fn can acquire that it did not make itself, itself or in a
// function that it calls. What fn gets from its caller is for the caller as if it did it itself.
func (t *translator) acquiresGiven(fn *types.Func) acquireFrom {
	fn = fn.Origin()
	if fn.Pkg() != t.pkg {
		from, known := t.depFactsOf(fn.Pkg()).acquiresGiven[funcKey(fn)]
		if !known {
			return fromOther
		}
		return from
	}
	if t.acquireGiven == nil {
		t.acquireGiven = map[*types.Func]acquireFrom{}
		t.otherWaits = map[ast.Node]*types.Func{}
		t.flowGiven(t.acquireGiven, false)
	}
	return t.acquireGiven[fn]
}

// givenCall is a use of the function fn in the body of another one. args tells where its arguments
// come from.
type givenCall struct {
	at   ast.Node
	fn   *types.Func
	args acquireFrom
}

// flowGiven writes what acquiresGiven says, or with waits what waitsGiven says, for each function of
// the package to given.
func (t *translator) flowGiven(given map[*types.Func]acquireFrom, waits bool) {
	calls := map[*types.Func][]givenCall{}
	var values []funcValue
	if waits {
		values = t.funcValues()
	}
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if fd.Body == nil {
			return
		}
		given[fn] = t.acquiresHere(fd, true, waits)
		b := t.newBodyFlow(fd)
		b.fresh, b.otherCode = map[*types.Var]uint8{}, waits
		args := map[ast.Node]acquireFrom{} // of the calls, and of the names of their functions
		released := map[ast.Node]bool{}
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				from := b.syncOf(recvArgs(t, n)...)
				args[n] = from
				switch f := ast.Unparen(n.Fun).(type) {
				case *ast.Ident:
					args[f] = from
				case *ast.SelectorExpr:
					args[f.Sel] = from
					// A Lock of a type around a lock, as in ownLock.
					released[f.Sel] = waits && strings.HasSuffix(f.Sel.Name, "Lock") && unlocks(fd, f.X)
				}
			case *ast.SelectorExpr:
				if _, ok := args[n.Sel]; waits && !ok {
					args[n.Sel] = b.valueArgs(n, values)
				}
			case *ast.Ident:
				if _, ok := args[n]; waits && !ok && t.isFuncName(n) {
					args[n] = b.valueArgs(n, values)
				}
			}
			if released[n] {
				return true
			}
			from, ok := args[n]
			if !ok {
				from = fromOther // a function value
			}
			for _, g := range t.calledBy(n) {
				if waits && !t.hasCode(g.Pkg()) {
					continue // that the library waits for no such goroutine is an assumption
				}
				if _, byLibrary := n.(*ast.CallExpr); waits && byLibrary && g.Name() == "Lock" {
					continue // only a Cond calls it, and its Wait counts
				}
				calls[fn] = append(calls[fn], givenCall{n, g, from})
			}
			for _, g := range t.otherCalls(n) {
				calls[fn] = append(calls[fn], givenCall{n, g, from})
			}
			return true
		})
	})
	t.passGiven(given, waits, calls)
	if waits {
		// What a call of a stored function waits for is known only now.
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if fd.Body != nil && t.runsStored(fd) {
				given[fn] = fromOther
			}
		})
		t.passGiven(given, waits, calls)
	}
}

// passGiven gives what each function can acquire to the ones that call it.
func (t *translator) passGiven(given map[*types.Func]acquireFrom, waits bool, calls map[*types.Func][]givenCall) {
	for changed := true; changed; {
		changed = false
		for fn, cs := range calls {
			for _, c := range cs {
				other := t.otherModule(c.fn.Pkg())
				var from acquireFrom
				if waits || other {
					from = t.waitsGiven(c.fn)
				} else {
					from = t.acquiresGiven(c.fn)
				}
				switch {
				case from == fromCaller, from == guarded && c.args != fromCaller:
					from = c.args
				}
				if from > given[fn] {
					given[fn], changed = from, true
				}
				if other && !waits && from >= fromCaller {
					t.otherWaits[c.at] = c.fn
				}
			}
		}
	}
}

// syncOf tells where the values of the expressions have something to acquire from.
func (b *bodyFlow) syncOf(es ...ast.Expr) (from acquireFrom) {
	for _, e := range es {
		from = max(from, b.syncIn(e))
	}
	return from
}

func (b *bodyFlow) syncIn(e ast.Expr) acquireFrom {
	t := b.t
	ty := t.typeOf(e)
	if ty == nil {
		return fromOther
	}
	if isNil(t.info, e) || t.info.Types[e].IsType() || !t.holdsSyncIn(ty, t.hasCode, !b.otherCode) && !holdsWord(ty) {
		return ownOnly
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.FuncLit:
		return ownOnly // its body is a part of this one
	case *ast.Ident:
		if b.otherCode && t.isFuncName(x) {
			return ownOnly // what it can get is in valueArgs
		}
	case *ast.CompositeLit:
		from := ownOnly
		for _, el := range x.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			from = max(from, b.syncIn(el))
		}
		return from
	case *ast.UnaryExpr:
		if _, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND {
			return b.syncIn(x.X)
		}
	case *ast.CallExpr:
		args := b.syncOf(recvArgs(t, x)...)
		fn := t.callee(x)
		if t.info.Types[x.Fun].IsType() || t.info.Types[x.Fun].IsBuiltin() || fn != nil && !t.hasCode(fn.Pkg()) {
			return args
		} else if fn == nil || typeOfRecv(fn) != types.Typ[types.Invalid] && types.IsInterface(typeOfRecv(fn)) {
			return fromOther
		}
		if from := t.givesSync(fn); from != fromCaller {
			return from
		}
		return args
	}
	switch v := rootOf(t.info, e); {
	case v == nil || isGlobalVar(v):
		return fromOther
	case slices.Contains(allParams(t.funcObj(b.fd).Type().(*types.Signature)), v):
		return fromCaller
	case !b.isFresh(v) && !b.fromOwnCalls(v):
		return fromOther
	case b.copiesSync():
		return fromCaller
	}
	return ownOnly
}

// fromOwnCalls tells if the local variable v gets only the results of calls that give something new.
func (b *bodyFlow) fromOwnCalls(v *types.Var) bool {
	t := b.t
	if own, ok := b.ownCalls[v]; ok || v.Pos() < b.fd.Pos() || v.Pos() >= b.fd.End() {
		return own
	}
	if b.ownCalls == nil {
		b.ownCalls = map[*types.Var]bool{}
	}
	b.ownCalls[v] = false // for a variable that takes a value from itself
	own, found := true, false
	get := func(lhs, rhs []ast.Expr) {
		for i, l := range lhs {
			id, ok := ast.Unparen(l).(*ast.Ident)
			if !ok || t.info.ObjectOf(id) != v {
				continue
			}
			found = true
			var e ast.Expr
			if len(rhs) == 1 {
				e = rhs[0]
			} else if i < len(rhs) {
				e = rhs[i]
			}
			_, ok = e.(*ast.CallExpr)
			own = own && (ok || b.otherCode && isComposite(e)) && b.syncIn(e) == ownOnly
		}
	}
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			get(n.Lhs, n.Rhs)
		case *ast.ValueSpec:
			for i, id := range n.Names {
				if t.info.Defs[id] == v {
					get([]ast.Expr{id}, n.Values[min(i, len(n.Values)):])
				}
			}
		case *ast.UnaryExpr:
			id, ok := ast.Unparen(n.X).(*ast.Ident)
			own = own && !(n.Op == token.AND && ok && t.info.Uses[id] == v)
		}
		return true
	})
	b.ownCalls[v] = own && found
	return own && found
}

// givesSync tells where the results of the function fn of the program have something to acquire from.
func (t *translator) givesSync(fn *types.Func) acquireFrom {
	fn = fn.Origin()
	if fn.Pkg() != t.pkg {
		from, known := t.depFactsOf(fn.Pkg()).givesSync[funcKey(fn)]
		if !known {
			return fromOther
		}
		return from
	}
	if t.syncGiven == nil {
		t.syncGiven = map[*types.Func]acquireFrom{}
		for changed := true; changed; {
			changed = false
			t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
				if from := t.givesSyncHere(fd, fn); from > t.syncGiven[fn] {
					t.syncGiven[fn], changed = from, true
				}
			})
		}
	}
	return t.syncGiven[fn]
}

func (t *translator) givesSyncHere(fd *ast.FuncDecl, fn *types.Func) (from acquireFrom) {
	res := fn.Type().(*types.Signature).Results()
	if ty := types.Type(res); fd.Body == nil || !t.holdsSyncIn(ty, t.hasCode, true) && !holdsWord(ty) {
		if fd.Body == nil {
			return fromOther
		}
		return ownOnly
	}
	b := t.newBodyFlow(fd)
	b.fresh, b.otherCode = map[*types.Var]uint8{}, t.opts.source
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			from = max(from, b.syncOf(n.Results...))
			if len(n.Results) == 0 && res.Len() > 0 {
				from = fromOther // named results
			}
		}
		return true
	})
	return from
}

// copiesSync tells if the body uses something to acquire that it got in a parameter in another way
// than to call a method of it or to compare it with nil: then each local variable can have it.
func (b *bodyFlow) copiesSync() bool {
	t := b.t
	if b.syncCopies == 0 {
		b.syncCopies = 1
		params := allParams(t.funcObj(b.fd).Type().(*types.Signature))
		var stack []ast.Node
		ast.Inspect(b.fd.Body, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			stack = append(stack, n)
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			if v, ok := t.info.Uses[id].(*types.Var); !ok || !slices.Contains(params, v) {
				return true
			}
			place, parent := t.wholePlace(stack)
			switch p := parent.(type) {
			case *ast.SelectorExpr:
				if path, _, _ := sysNamed(t.typeOf(p.X)); path == "sync" || path == "sync/atomic" {
					return true
				}
			case *ast.BinaryExpr:
				if isNil(t.info, p.X) || isNil(t.info, p.Y) {
					return true
				}
			}
			if ty := t.typeOf(place); ty == nil || t.holdsSyncIn(ty, t.hasCode, !b.otherCode) || holdsWord(ty) {
				b.syncCopies = 2
			}
			return true
		})
	}
	return b.syncCopies == 2
}

// wholePlace gives the place around the identifier at the end of the stack, such as v.a[i].b, and
// the node that uses it.
func (t *translator) wholePlace(stack []ast.Node) (place ast.Expr, parent ast.Node) {
	i := len(stack) - 1
	place = stack[i].(ast.Expr)
	for ; i > 0; i-- {
		switch p := stack[i-1].(type) {
		case *ast.SelectorExpr:
			if p.X == place && (t.info.Selections[p] == nil || t.info.Selections[p].Kind() != types.FieldVal) {
				return place, p
			}
			place = p
		case *ast.IndexExpr:
			if p.X != place {
				return place, p
			}
			place = p
		case *ast.ParenExpr, *ast.StarExpr:
			place = p.(ast.Expr)
		default:
			return place, p
		}
	}
	return place, nil
}

// holdsWord tells if the type has a pointer to memory with a word that a function of sync/atomic takes.
func holdsWord(ty types.Type) (found bool) {
	word := func(ty types.Type) (found bool) {
		typesIn(ty, func(ty types.Type) {
			switch u := ty.Underlying().(type) {
			case *types.Basic:
				found = found || slices.Contains([]types.BasicKind{types.Int32, types.Int64, types.Uint32, types.Uint64, types.Uintptr, types.UnsafePointer}, u.Kind())
			case *types.Pointer:
				found = true
			}
		})
		return found
	}
	typesIn(ty, func(ty types.Type) {
		switch u := ty.Underlying().(type) {
		case *types.Pointer:
			found = found || word(u.Elem())
		case *types.Slice:
			found = found || word(u.Elem())
		case *types.Basic:
			found = found || u.Kind() == types.UnsafePointer
		}
	})
	return found
}
