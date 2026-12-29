package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// What a //lean:trusted body does to the state of the package (issue #891).
//
// The contract of a function has a default frame (frameText): the
// package-level variables and the nodes of the heap that it does not write
// are the same after it. For a translated function the proof checks the
// frame. For a trusted one it is a part of the axiom that the user did not
// write, so it must be true for each thing that the Go code can do. The
// translated code calls only what the model has: an interface method calls
// one of the cases of its closed sum type. A trusted body can also put any
// other value in an interface and call its method, itself or in a function
// of the standard library (sort.Sort, reflect).
//
// So the state that a trusted body uses is the state that each function of
// the program uses that it can run: a function that it names, each method of
// the program with the name of an interface method that it calls, and the
// methods of the values that it gives to the standard library in an
// interface. The same holds for the bodies of these functions, also those that
// go2lean leaves out of the model. A node of the heap that the body gives to
// the standard library is read, and written if go2lean does not know that the
// function only reads (stdReads).

// stateUse is what a function can do to the state when it runs.
type stateUse struct {
	uses bool        // it reads or writes the state
	eff  *heapEffect // what it writes
	// calls are the functions of the package and of its imports that the
	// body names.
	calls map[*types.Func]bool
	// dynamic are the names of the methods that it calls on a value whose
	// type it does not know: a package that imports this one can give it a
	// value. See anyMethod and libraryMethod.
	dynamic map[string]bool
	// deps are the packages of the program whose state it can use.
	deps map[string]*types.Package
	// vars are the packages of the program of which it names a variable that
	// can hold a function: any function of that package.
	vars map[*types.Package]bool
	// given are the marked types that the body gives to a function of
	// another package of the program.
	given map[*types.Func][]*types.TypeName
	input bool // it reads an input (trustedinput.go)
	late  bool // it can run code after it returns (trustedlate.go)
	// lateResult: that code can write memory that the function gives back.
	lateResult bool
	// waited: it has a goroutine that writes, and waits for it unless it
	// panics. recovers: it can go on after a panic of the code that it calls.
	waited, recovers bool
	recv, arg        memUse // what a method can do with its receiver and its first argument (paramUses)
	reads            bool   // it can run assembly with a //lean:reads line (checkReads)
	// runs are the libraries whose registered code it can run (registered.go).
	runs library
	// held: it writes memory that a package-level variable of the program points to, or that
	// a function in one can have (registered.go).
	held bool
	// funcCalls has the sigKey of the function values that it calls.
	funcCalls map[string]bool
}

func newStateUse() *stateUse {
	return &stateUse{eff: newHeapEffect(), calls: map[*types.Func]bool{}, dynamic: map[string]bool{},
		deps: map[string]*types.Package{}, vars: map[*types.Package]bool{}, given: map[*types.Func][]*types.TypeName{}, funcCalls: map[string]bool{}}
}

// addBody adds what the body with the use o itself does.
func (u *stateUse) addBody(o *stateUse) {
	u.addFlags(o)
	u.uses = u.uses || o.uses
	u.eff.add(o.eff)
	maps.Copy(u.calls, o.calls)
	maps.Copy(u.dynamic, o.dynamic)
	maps.Copy(u.deps, o.deps)
	maps.Copy(u.vars, o.vars)
	maps.Copy(u.funcCalls, o.funcCalls)
	for fn, tns := range o.given {
		u.given[fn] = append(u.given[fn], tns...)
	}
}

// addFlags adds what holds for a function that calls one with the use o, and
// tells if u changed.
func (u *stateUse) addFlags(o *stateUse) bool {
	was := *u
	u.input, u.late, u.lateResult = u.input || o.input, u.late || o.late, u.lateResult || o.lateResult
	u.waited, u.recovers, u.reads = u.waited || o.waited, u.recovers || o.recovers, u.reads || o.reads
	u.runs |= o.runs
	u.held = u.held || o.held
	return u.held != was.held || u.runs != was.runs || u.reads != was.reads || u.input != was.input || u.late != was.late || u.lateResult != was.lateResult || u.waited != was.waited || u.recovers != was.recovers
}

// Two elements of stateUse.dynamic: each method, and the ones of
// libraryCalls.
const (
	anyMethod     = "*"
	libraryMethod = "library"
)

// canCall tells if the names of stateUse.dynamic have the method name.
func canCall(dynamic map[string]bool, name string) bool {
	return dynamic[anyMethod] || dynamic[name] || dynamic[libraryMethod] && libraryCalls[name]
}

// onlyNumbers tells if fn has no body and gets no value with a method, or a
// function, that it can call: numbers, memory with only numbers, and what the
// //lean:same_pointers line of caller permits, if caller is not nil.
func (t *translator) onlyNumbers(fn *types.Func, caller *ast.FuncDecl) bool {
	fd := t.declOf(fn)
	return fd != nil && fd.Body == nil && hasNoEscape(fd) && !slices.ContainsFunc(allParams(fn.Type().(*types.Signature)), func(p *types.Var) bool {
		return !noPointer(p.Type()) && !t.noEscape(fd, p) && !t.samePointers(caller, fn, p)
	})
}

// findStateUses computes stateUses for each function that the package
// declares: a least fixed point over the calls.
func (t *translator) findStateUses() {
	t.stateUses = map[*types.Func]*stateUse{}
	if t.paramUses == nil {
		t.findParamUses()
	}
	methods := map[string][]*types.Func{}
	var fns []*types.Func
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if fd.Recv != nil {
			methods[fn.Name()] = append(methods[fn.Name()], fn)
		}
		if fd.Body != nil {
			fns = append(fns, fn)
			t.stateUses[fn] = t.bodyState(fd)
		}
	})
	if fd := t.varCode(); fd != nil {
		fn := t.funcObj(fd)
		fns = append(fns, fn)
		t.stateUses[fn] = t.bodyState(fd)
	}
	type body struct {
		fd *ast.FuncDecl // or nil
		u  *stateUse
		r  *registered // or nil
	}
	var bodies []body
	for _, fn := range fns {
		bodies = append(bodies, body{t.declOf(fn), t.stateUses[fn], nil})
	}
	t.findRegistered()
	for _, r := range t.registered {
		bodies = append(bodies, body{nil, r.use, r})
	}
	imports := t.programImports()
	for changed := true; changed; {
		changed = false
		for _, b := range bodies {
			u := b.u
			n := len(u.dynamic) + len(u.deps) + len(u.funcCalls)
			uses := u.uses
			from := func(f *types.Func, caller *ast.FuncDecl) {
				o := t.stateUses[f]
				if o == nil {
					if !t.onlyNumbers(f, caller) { // no argument has a method that it can call
						u.dynamic[anyMethod] = true // it has no body
					}
					u.input = true
				} else {
					changed = u.addFlags(o) || changed
					u.uses = u.uses || o.uses
					changed = u.eff.add(o.eff) || changed
					maps.Copy(u.dynamic, o.dynamic)
					maps.Copy(u.funcCalls, o.funcCalls)
					maps.Copy(u.deps, o.deps)
				}
			}
			for f := range u.calls {
				if f.Pkg() == t.pkg {
					from(f, b.fd)
					continue
				}
				m := t.depModelOf(f)
				o := m.stateUses[funcKey(f)]
				if o == nil {
					u.dynamic[anyMethod] = true // it has no body, or go2lean cannot read it
					u.input = true
					continue
				}
				changed = u.addFlags(o) || changed
				maps.Copy(u.dynamic, o.dynamic)
				maps.Copy(u.funcCalls, o.funcCalls)
				t.usesDep(u, f.Pkg(), o)
				for _, tn := range u.given[f] {
					u.uses = u.uses || len(o.dynamic) > 0
					if o.dynamic[anyMethod] {
						changed = u.eff.write(tn, "*") || changed
						u.eff.allocs[tn] = true
					}
				}
			}
			for p := range u.vars {
				if p == t.pkg {
					for _, f := range fns {
						from(f, nil)
					}
					continue
				}
				for _, o := range t.depModelOfPkg(p).stateUses {
					changed = u.addFlags(o) || changed
					maps.Copy(u.dynamic, o.dynamic)
					maps.Copy(u.funcCalls, o.funcCalls)
					t.usesDep(u, p, o)
				}
			}
			for name, ms := range methods {
				if canCall(u.dynamic, name) {
					for _, m := range ms {
						from(m, nil)
					}
				}
			}
			if len(u.dynamic) > 0 {
				imports := imports
				if b.r != nil {
					imports = t.allDeps()
				}
				for _, p := range imports {
					for key, o := range t.depModelOfPkg(p).stateUses {
						if _, name, ok := strings.Cut(key, "."); ok && canCall(u.dynamic, name) {
							maps.Copy(u.funcCalls, o.funcCalls)
							changed = u.addFlags(o) || changed
							t.usesDep(u, p, o)
						}
					}
				}
			}
			u.uses = u.uses || len(u.deps) > 0
			changed = b.r != nil && t.addFuncCalls(b.r) || changed || u.uses != uses || len(u.dynamic)+len(u.deps)+len(u.funcCalls) != n
		}
	}
	t.findRegisteredWhy()
}

// varCode gives a function with the values of the package-level variables that
// have a function literal in them, or nil: the literal is the code of no
// function that the package declares, and a hook variable can have it.
func (t *translator) varCode() *ast.FuncDecl {
	var lits []*ast.FuncLit
	for _, f := range t.files {
		for _, d := range f.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok || g.Tok != token.VAR {
				continue
			}
			for _, s := range g.Specs {
				for _, v := range s.(*ast.ValueSpec).Values {
					ast.Inspect(v, func(n ast.Node) bool {
						if lit, ok := n.(*ast.FuncLit); ok {
							lits = append(lits, lit)
							return false
						}
						return true
					})
				}
			}
		}
	}
	if len(lits) == 0 {
		return nil
	}
	return t.litCode(lits)
}

// litCode gives a function with the function literals lits as its body.
func (t *translator) litCode(lits []*ast.FuncLit) *ast.FuncDecl {
	body := &ast.BlockStmt{Lbrace: lits[0].Pos(), Rbrace: lits[len(lits)-1].End()}
	for _, lit := range lits {
		body.List = append(body.List, &ast.ExprStmt{X: lit})
	}
	id := ast.NewIdent("(the values of the variables)")
	t.info.Defs[id] = types.NewFunc(body.Lbrace, t.pkg, id.Name, types.NewSignatureType(nil, nil, nil, nil, nil, false))
	return &ast.FuncDecl{Name: id, Type: &ast.FuncType{Func: body.Lbrace, Params: &ast.FieldList{}}, Body: body}
}

// trustedState gives stateUses of fd if it is a trusted function, or nil.
func (t *translator) trustedState(fd *ast.FuncDecl) *stateUse {
	if !docHas(fd.Doc, "//lean:trusted") {
		return nil
	}
	return t.stateUses[t.funcObj(fd)]
}

// usesDep records in u the use o of the state by a function of the package p
// of the program, as far as this package can see that state.
func (t *translator) usesDep(u *stateUse, p *types.Package, o *stateUse) {
	if m := t.depModelOfPkg(p); o.uses && m.err == nil && len(m.slots) > 0 {
		u.deps[p.Path()] = p
	}
}

// bodyState gives what the body of fd itself does.
func (t *translator) bodyState(fd *ast.FuncDecl) *stateUse {
	u := newStateUse()
	u.eff = t.bodyEffect(fd.Body, true)
	b := t.newBodyFlow(fd)
	u.late, u.lateResult = len(b.late) > 0, b.lateLocals()
	u.waited, u.recovers, u.reads = b.waitedWrites(), b.recovers(), len(namesIn(fd, "reads")) > 0
	if fd.Recv != nil {
		u.recv, u.arg = t.paramUse(t.funcObj(fd), 0), t.paramUse(t.funcObj(fd), 1)
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			return true
		}
		u.input = u.input || b.readsUnseen(n)
		u.uses = u.uses || t.heapDirect(n)
		for _, tn := range t.otherNodePlaces(n) {
			u.uses = true
			u.eff.write(tn, "*")
			u.eff.allocs[tn] = true
			if tn.Pkg() != t.pkg {
				u.deps[tn.Pkg().Path()] = tn.Pkg()
			}
		}
		switch n := n.(type) {
		case *ast.Ident:
			u.runs |= t.runsLibrary(n)
			if v, ok := t.info.Uses[n].(*types.Var); ok && isGlobalVar(v) && (v.Pkg() == t.pkg || t.isDep(v.Pkg())) {
				if holdsCode(v.Type()) {
					u.vars[v.Pkg()] = true
					u.held = u.held || v.Pkg() == t.pkg && t.captures() || v.Pkg() != t.pkg && t.depFactsOf(v.Pkg()).captures
				}
				u.held = u.held || holdsVisible(v.Type()) && b.memory(n, flowState{})&givesOrWrites != 0
			}
			f, ok := t.info.Uses[n].(*types.Func)
			if !ok {
				return true
			}
			f = f.Origin()
			if recv := f.Type().(*types.Signature).Recv(); recv != nil && types.IsInterface(recv.Type()) {
				u.dynamic[f.Name()] = true
			} else if f.Pkg() == t.pkg || t.isDep(f.Pkg()) {
				u.calls[f] = true
			}
		case *ast.CallExpr:
			if tv := t.info.Types[n.Fun]; tv.IsValue() && t.callee(n) == nil {
				if sig, ok := tv.Type.Underlying().(*types.Signature); ok {
					u.funcCalls[sigKey(sig)] = true
				}
			}
			t.argsState(u, n)
		case *ast.AssignStmt:
			if slices.ContainsFunc(n.Lhs, b.outsidePlace) {
				for _, r := range n.Rhs {
					if t.holdsInterface(t.typeOf(r)) {
						u.dynamic[anyMethod] = true
					}
					t.dynMethods(t.typeOf(r), func(m *types.Func) { u.calls[m] = true })
				}
			}
		}
		if e, ok := n.(ast.Expr); ok {
			if tn, f := t.nodePlace(e); tn != nil && b.memory(e, flowState{shared: true}) != 0 {
				u.eff.write(tn, f) // &p.f, or the slice p.f, in a call
			}
		}
		return true
	})
	return u
}

// argsState records what a function of the standard library, or of another
// package, can do with the arguments of the call c: the methods that it can
// call, and the nodes of the heap that it can read and write.
func (t *translator) argsState(u *stateUse, c *ast.CallExpr) {
	fn := t.callee(c)
	if tv := t.info.Types[c.Fun]; tv.IsType() {
		if b, ok := tv.Type.Underlying().(*types.Basic); !ok || b.Kind() != types.UnsafePointer {
			return
		}
	} else if fn == nil {
		// A builtin (the ones of unsafe get no node), or a function value: a
		// function of the package that is one is named in a body, and a
		// function value of the translated code does not use the state
		// (checkHeapUses).
		return
	} else if fn.Pkg() == nil || fn.Pkg() == t.pkg {
		return
	}
	args := c.Args
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil {
		args = append([]ast.Expr{sel.X}, args...)
	}
	open := fn == nil || t.takesInterface(c)
	for _, a := range args {
		ty := t.typeOf(a)
		// The type of a value in an interface is not known.
		hidden := t.holdsInterface(ty)
		stores := heapReach(ty, map[types.Type]bool{})
		if hidden {
			stores = t.markedTypes()
		}
		if fn != nil && t.isDep(fn.Pkg()) {
			u.given[fn.Origin()] = append(u.given[fn.Origin()], stores...)
			continue
		}
		known := fn != nil && t.onlyReads(fn, c) && !t.writesArg(fn, c, a)
		if len(stores) > 0 {
			u.uses = true
		}
		for _, tn := range stores {
			if !known {
				u.eff.write(tn, "*")
				u.eff.allocs[tn] = true
			}
		}
		switch {
		case hidden && known:
			u.dynamic[libraryMethod] = true
		case hidden:
			u.dynamic[anyMethod] = true
		case open:
			t.dynMethods(ty, func(m *types.Func) {
				if !known || libraryCalls[m.Name()] {
					u.calls[m] = true
				}
			})
		}
	}
}

// onlyReads tells if the call c of the function fn of the standard library
// only reads the nodes of the heap in its arguments, and calls no method of
// them other than the ones of libraryCalls.
func (t *translator) onlyReads(fn *types.Func, c *ast.CallExpr) bool {
	_, ok := stdReadsOf(fn)
	if fn.Pkg().Path() == "reflect" && fn.Name() == "ValueOf" {
		return false // the result can call each method, and write through a pointer
	}
	return ok || fn.Pkg().Path() == "errors" || !t.otherModule(fn.Pkg()) && t.modelsCall(c)
}

// otherNodePlaces gives the marked types whose nodes the code can write at n
// without a place that nodePlace sees: the type of the pointer is not *T.
//
//   - a pointer to another type with the same underlying type, a named pointer
//     type, or a type parameter that can be one;
//   - a pointer in an embedded field;
//   - a generic function or type of the program with the type argument T, which
//     has *T as a pointer to its type parameter;
//   - unsafe, which gives each address.
func (t *translator) otherNodePlaces(n ast.Node) []*types.TypeName {
	var out []*types.TypeName
	if e, ok := n.(ast.Expr); ok {
		if tv := t.info.Types[e]; tv.IsValue() {
			out = t.otherPointers(tv.Type)
		}
	}
	switch n := n.(type) {
	case *ast.SelectorExpr:
		if s := t.info.Selections[n]; s != nil {
			ty := s.Recv()
			for _, i := range s.Index()[:len(s.Index())-1] {
				if p, ok := ty.Underlying().(*types.Pointer); ok {
					ty = p.Elem()
				}
				st, ok := ty.Underlying().(*types.Struct)
				if !ok {
					break
				}
				ty = st.Field(i).Type()
				if tn := heapPtrElem(ty); tn != nil {
					out = append(out, tn.Obj())
				}
			}
		}
	case *ast.Ident:
		if fn, ok := t.info.Uses[n].(*types.Func); ok && (fn.Pkg() == t.pkg || t.isDep(fn.Pkg())) {
			out = append(out, t.markedArgs(t.info.Instances[n].TypeArgs)...)
		}
		if o := t.info.Uses[n]; o != nil && o.Pkg() == types.Unsafe && !slices.Contains([]string{"Sizeof", "Alignof", "Offsetof"}, o.Name()) {
			out = append(out, t.markedTypes()...)
		}
	}
	return out
}

// markedArgs gives the marked types T that are type arguments, and those that
// a type argument has another pointer to.
func (t *translator) markedArgs(args *types.TypeList) (out []*types.TypeName) {
	for i := 0; i < args.Len(); i++ {
		if n := heapNamed(args.At(i)); n != nil {
			out = append(out, n.Obj())
		}
		out = append(out, t.otherPointers(args.At(i))...)
	}
	return out
}

// otherPointers gives the marked types T for which a value of type ty can
// have an address of a node with a type that is not *T.
func (t *translator) otherPointers(ty types.Type) []*types.TypeName {
	if out, ok := t.otherPtrs[ty]; ok {
		return out
	}
	if t.otherPtrs == nil {
		t.otherPtrs = map[types.Type][]*types.TypeName{}
	}
	t.otherPtrs[ty] = nil // a type that contains itself
	var out []*types.TypeName
	add := func(ty types.Type) {
		p, ok := ty.Underlying().(*types.Pointer)
		if !ok || isHeapPtr(ty) {
			return
		}
		if n := heapNamed(p.Elem()); n != nil {
			out = append(out, n.Obj())
			return
		}
		if isTypeParam(p.Elem()) {
			return
		}
		for _, tn := range t.markedTypes() {
			if types.IdenticalIgnoreTags(p.Elem().Underlying(), tn.Type().Underlying()) {
				out = append(out, tn)
			}
		}
	}
	typesIn(ty, func(ty types.Type) {
		if tp, ok := ty.(*types.TypeParam); ok {
			i, _ := tp.Constraint().Underlying().(*types.Interface)
			for k := 0; i != nil && k < i.NumEmbeddeds(); k++ {
				terms := []types.Type{i.EmbeddedType(k)}
				if u, ok := terms[0].(*types.Union); ok {
					terms = nil
					for j := 0; j < u.Len(); j++ {
						terms = append(terms, u.Term(j).Type())
					}
				}
				for _, term := range terms {
					if n := heapPtrElem(term); n != nil {
						out = append(out, n.Obj())
					} else {
						add(term)
					}
				}
			}
			return
		}
		if n, ok := ty.(*types.Named); ok && n.TypeArgs().Len() > 0 && (n.Obj().Pkg() == t.pkg || t.isDep(n.Obj().Pkg())) {
			out = append(out, t.markedArgs(n.TypeArgs())...)
		}
		add(ty)
	})
	t.otherPtrs[ty] = out
	return out
}

// writesArg tells if go2lean knows that the function fn of the standard
// library writes the argument a of the call c.
func (t *translator) writesArg(fn *types.Func, c *ast.CallExpr, a ast.Expr) bool {
	if r, ok := stdReadsOf(fn); ok {
		return r.to > 0 && slices.Index(c.Args, a) >= r.to // a function
	}
	return slices.ContainsFunc(t.inoutArgs(c), func(w ast.Expr) bool { return a.Pos() <= w.Pos() && w.End() <= a.End() })
}

// nodePlace gives the marked type and the field, or "*", if e is a field of a
// node of the heap or the node: p.f or *p.
func (t *translator) nodePlace(e ast.Expr) (*types.TypeName, string) {
	switch x := e.(type) {
	case *ast.SelectorExpr:
		if s := t.info.Selections[x]; s == nil || s.Kind() != types.FieldVal {
			return nil, ""
		}
		if n := heapPtrElem(t.typeOf(x.X)); n != nil {
			if len(t.info.Selections[x].Index()) > 1 {
				return n.Obj(), "*" // a field of an embedded struct
			}
			return n.Obj(), x.Sel.Name
		}
	case *ast.StarExpr:
		if tv := t.info.Types[x]; tv.IsValue() {
			if n := heapPtrElem(t.typeOf(x.X)); n != nil {
				return n.Obj(), "*"
			}
		}
	}
	return nil, ""
}

// dynMethods calls visit for the methods of the values in a value of type ty
// that a function can call if it gets the value in an interface. The types
// can be of another package of the program.
func (t *translator) dynMethods(ty types.Type, visit func(*types.Func)) {
	for _, m := range t.heldOf(ty).methods {
		visit(m)
	}
}

// typeHeld is what a value of a type can have in it.
type typeHeld struct {
	methods []*types.Func // see dynMethods
	iface   bool          // see holdsInterface
}

// heldOf gives the typeHeld of ty, computed once: the analysis of the bodies
// asks for it at each call, and the types of a large library hold hundreds of
// others.
func (t *translator) heldOf(ty types.Type) *typeHeld {
	if h := t.held[ty]; h != nil {
		return h
	}
	h := &typeHeld{}
	typesIn(ty, func(ty types.Type) {
		if n, ok := ty.(*types.Named); ok && (n.Obj().Pkg() == t.pkg || t.isDep(n.Obj().Pkg())) {
			for i := 0; i < n.NumMethods(); i++ {
				h.methods = append(h.methods, n.Method(i).Origin())
			}
		}
		h.iface = h.iface || isTypeParam(ty) || types.IsInterface(ty)
	})
	if t.held == nil {
		t.held = map[types.Type]*typeHeld{}
	}
	t.held[ty] = h
	return h
}

// allMethods gives the methods of the package.
func (t *translator) allMethods() []*types.Func {
	var out []*types.Func
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if fd.Recv != nil {
			out = append(out, fn)
		}
	})
	return out
}

// eachFunc calls visit for each function that the package declares, also for
// those that the translator leaves out.
func (t *translator) eachFunc(visit func(fd *ast.FuncDecl, fn *types.Func)) {
	for _, f := range t.files {
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok {
				if fn, ok := t.info.Defs[fd.Name].(*types.Func); ok {
					visit(fd, fn)
				}
			}
		}
	}
}

// markedTypes gives the types of the package marked //lean:heap.
func (t *translator) markedTypes() []*types.TypeName {
	if t.marked != nil {
		return *t.marked
	}
	out := []*types.TypeName{}
	for _, n := range t.pkg.Scope().Names() {
		if tn, ok := t.pkg.Scope().Lookup(n).(*types.TypeName); ok && heapNamed(tn.Type()) != nil {
			out = append(out, tn)
		}
	}
	out = slices.Clip(out)
	t.marked = &out
	return out
}

// holdsInterface tells if a value of type ty can hold an interface or a type
// parameter whose value has a type of the program. For an error that is a
// type with an Error method, which has no effect on the state in the model
// (errors.go).
func (t *translator) holdsInterface(ty types.Type) bool {
	return t.heldOf(ty).iface
}

// holdsCode tells if a value of type ty can hold a function: a function
// value, or an interface other than error.
func holdsCode(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		if _, ok := ty.Underlying().(*types.Signature); ok || types.IsInterface(ty) && !isError(ty) {
			found = true
		}
	})
	return found
}

// typesIn calls visit for ty and each type in it.
func typesIn(ty types.Type, visit func(types.Type)) {
	seen := map[types.Type]bool{}
	var walk func(ty types.Type)
	walk = func(ty types.Type) {
		ty = types.Unalias(ty)
		if ty == nil || seen[ty] {
			return
		}
		seen[ty] = true
		visit(ty)
		if isTypeParam(ty) {
			return
		}
		switch u := ty.Underlying().(type) {
		case *types.Pointer:
			walk(u.Elem())
		case *types.Slice:
			walk(u.Elem())
		case *types.Array:
			walk(u.Elem())
		case *types.Chan:
			walk(u.Elem())
		case *types.Map:
			walk(u.Key())
			walk(u.Elem())
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				walk(u.Field(i).Type())
			}
		case *types.Tuple:
			for i := 0; i < u.Len(); i++ {
				walk(u.At(i).Type())
			}
		}
	}
	walk(ty)
}

// takesInterface tells if the function of the call c has an interface in a
// parameter, or a type parameter with methods, so that it can call a method
// of an argument.
func (t *translator) takesInterface(c *ast.CallExpr) bool {
	sig, ok := t.typeOf(c.Fun).Underlying().(*types.Signature)
	if !ok || t.holdsInterface(sig.Params()) {
		return true
	}
	fn := t.callee(c)
	if fn == nil {
		return true
	}
	sig = fn.Origin().Type().(*types.Signature)
	if r := sig.Recv(); r != nil && !isFixed(r.Type()) && t.holdsInterface(r.Type()) {
		return true
	}
	for i := 0; i < sig.TypeParams().Len(); i++ {
		if u, ok := sig.TypeParams().At(i).Constraint().Underlying().(*types.Interface); ok && u.NumMethods() > 0 {
			return true
		}
	}
	return false
}

// programImports gives the packages of the program that the package imports,
// also through another one.
func (t *translator) programImports() []*types.Package {
	if t.progImports != nil {
		return *t.progImports
	}
	out := []*types.Package{}
	seen := map[*types.Package]bool{}
	var walk func(p *types.Package)
	walk = func(p *types.Package) {
		for _, q := range p.Imports() {
			if !seen[q] {
				seen[q] = true
				if t.isDep(q) {
					out = append(out, q)
					walk(q)
				}
			}
		}
	}
	walk(t.pkg)
	out = slices.Clip(out)
	t.progImports = &out
	return out
}
