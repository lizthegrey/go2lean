package translate

import (
	"bytes"
	"go/ast"
	"go/token"
	"go/types"
	"iter"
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
	// hidden is the part of dynamic that is of //lean:trusted functions: the model does not
	// show these calls (crossmethods.go).
	hidden map[string]bool
	// deps are the packages of the program whose state it can use.
	deps map[string]*types.Package
	// globals are the package-level variables of the program that it names, itself or in a
	// function of its package that it calls (hiddenvars.go).
	globals map[globalVar]bool
	// changes are the paths of the packages whose state it can change. Unlike deps it has each
	// one, also if this package does not import it or it has no model (registeredFor).
	changes map[string]bool
	// vars are the packages of the program of which it names a variable that
	// can hold a function: any function of that package.
	vars map[*types.Package]bool
	// given are the marked types that the body gives to a function of
	// another package of the program.
	given map[*types.Func][]*types.TypeName
	// givenDeps are the packages whose nodes it gives to such a function.
	givenDeps map[*types.Func][]*types.Package
	input     bool // it reads an input (trustedinput.go)
	late      bool // it can run code after it returns (trustedlate.go)
	// lateResult: that code can write memory that the function gives back.
	lateResult bool
	// waited: it has a goroutine that writes, and waits for it unless it
	// panics. recovers: it can go on after a panic of the code that it calls.
	waited, recovers bool
	// thrown: it can write the memory of a value that it recovers, or keep the memory
	// (writesRecovered).
	thrown bool
	early  []*types.Func // the functions of endsEarly
	recv   memUse        // what a method can do with its receiver (paramUses)
	args   []memUse      // the same for each argument
	reads  bool          // it can run assembly with a //lean:reads line (checkReads)
	// runs are the libraries whose registered code it can run (registered.go).
	runs library
	// held: it writes memory that a package-level variable of the program points to, or that
	// a function in one can have (registered.go).
	held  bool
	funcs bool // it can call a function value, or give one to other code (usesFuncs)
}

func newStateUse() *stateUse {
	return &stateUse{eff: newHeapEffect(), calls: map[*types.Func]bool{}, dynamic: map[string]bool{}, hidden: map[string]bool{}, changes: map[string]bool{},
		deps: map[string]*types.Package{}, globals: map[globalVar]bool{}, vars: map[*types.Package]bool{}, given: map[*types.Func][]*types.TypeName{}, givenDeps: map[*types.Func][]*types.Package{}}
}

// addBody adds what the body with the use o itself does.
func (u *stateUse) addBody(o *stateUse) {
	u.addFlags(o)
	u.uses = u.uses || o.uses
	u.eff.add(o.eff)
	u.early = append(u.early, o.early...)
	maps.Copy(u.calls, o.calls)
	maps.Copy(u.dynamic, o.dynamic)
	maps.Copy(u.hidden, o.hidden)
	maps.Copy(u.deps, o.deps)
	maps.Copy(u.globals, o.globals)
	maps.Copy(u.vars, o.vars)
	for fn, tns := range o.given {
		u.given[fn] = append(u.given[fn], tns...)
	}
	for fn, ps := range o.givenDeps {
		u.givenDeps[fn] = append(u.givenDeps[fn], ps...)
	}
}

// addFlags adds what holds for a function that calls one with the use o, and
// tells if u changed.
func (u *stateUse) addFlags(o *stateUse) bool {
	was, n := *u, len(u.changes)
	maps.Copy(u.changes, o.changes)
	u.input, u.late, u.lateResult = u.input || o.input, u.late || o.late, u.lateResult || o.lateResult
	u.waited, u.recovers, u.reads = u.waited || o.waited, u.recovers || o.recovers, u.reads || o.reads
	u.runs |= o.runs
	u.thrown = u.thrown || o.thrown
	u.held, u.funcs = u.held || o.held, u.funcs || o.funcs
	return len(u.changes) != n || u.thrown != was.thrown || u.funcs != was.funcs || u.held != was.held || u.runs != was.runs || u.reads != was.reads || u.input != was.input || u.late != was.late || u.lateResult != was.lateResult || u.waited != was.waited || u.recovers != was.recovers
}

// addChanges adds the packages of u.eff to u.changes, and tells if u changed.
func (u *stateUse) addChanges() bool {
	n := len(u.changes)
	for tn := range u.eff.writes {
		u.changes[tn.Pkg().Path()] = true
	}
	for tn := range u.eff.allocs {
		u.changes[tn.Pkg().Path()] = true
	}
	for v := range u.eff.vars {
		u.changes[v.Pkg().Path()] = true
	}
	return len(u.changes) != n
}

// Two elements of stateUse.dynamic: each method, and the ones of
// libraryCalls.
const (
	anyMethod     = "*"
	libraryMethod = "library"
)

// canCall tells if the names of stateUse.dynamic have the method name. The Error of an error
// of the library can print a value in it: that of a *net.OpError calls the String of its
// Addr. So a call of Error can be one of each method of fmtCalls (issue #1721).
func canCall(dynamic map[string]bool, name string) bool {
	return dynamic[anyMethod] || dynamic[name] || dynamic["Error"] && slices.Contains(fmtCalls, name) || dynamic[libraryMethod] && libraryCalls[name]
}

// addDep adds what a function of the package p of the program does, with the use o, to the
// use u of a function that can run it. It tells if the flags of u changed.
func (t *translator) addDep(u *stateUse, p *types.Package, o *stateUse) bool {
	maps.Copy(u.dynamic, o.dynamic)
	if callsUnseen(o.dynamic) {
		u.dynamic[anyMethod] = true
	}
	maps.Copy(u.hidden, o.hidden)
	if o.uses {
		maps.Copy(u.deps, o.deps) // it can use the nodes of a third package
	}
	t.usesDep(u, p, o)
	return u.addFlags(o)
}

// callsUnseen tells if a function of another package with these names in stateUse.dynamic can
// run any method. It calls a method of an interface, and does not see each value that is in
// it: this package can give it a value of the library, such as an *exec.Cmd, whose Run
// calls the Write of its Stdout. The Error of an error calls only the methods of fmtCalls
// (canCall), and what the library calls when it only reads a value (libraryMethod) calls
// only methods with such names.
func callsUnseen(dynamic map[string]bool) bool {
	for name := range dynamic {
		if name != "Error" && name != libraryMethod {
			return true
		}
	}
	return false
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
			n := len(u.dynamic) + len(u.hidden) + len(u.deps) + len(u.globals)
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
					maps.Copy(u.hidden, o.hidden)
					maps.Copy(u.deps, o.deps)
					maps.Copy(u.globals, o.globals)
				}
			}
			for _, f := range u.early {
				var o *stateUse
				if f.Pkg() == t.pkg {
					o = t.stateUses[f]
				} else {
					o = t.depModelOf(f).stateUses[funcKey(f)]
				}
				if (o == nil || o.waited) && !u.recovers {
					u.recovers, changed = true, true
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
				changed = t.addDep(u, f.Pkg(), o) || changed
				for _, tn := range u.given[f] {
					u.uses = u.uses || len(o.dynamic) > 0
					if callsUnseen(o.dynamic) {
						changed = u.eff.write(tn, "*") || changed
						u.eff.allocs[tn] = true
					}
				}
				for _, p := range u.givenDeps[f] {
					if len(o.dynamic) > 0 {
						t.usesNodes(u, p)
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
					changed = t.addDep(u, p, o) || changed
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
					imports = t.programImports()
				}
				for _, p := range imports {
					for key, o := range t.depModelOfPkg(p).stateUses {
						if _, name, ok := strings.Cut(key, "."); ok && canCall(u.dynamic, name) {
							// What the method calls can be a method of this package (issue #1713).
							changed = t.addDep(u, p, o) || changed
						}
					}
				}
			}
			u.uses = u.uses || len(u.deps) > 0
			changed = u.addChanges() || changed
			if b.fd != nil && docHas(b.fd.Doc, "//lean:trusted") {
				maps.Copy(u.hidden, u.dynamic)
			}
			if r := b.r; r != nil && u.funcs && !r.funcs {
				t.addFuncs(r)
				changed = true
			}
			changed = changed || u.uses != uses || len(u.dynamic)+len(u.hidden)+len(u.deps)+len(u.globals) != n
		}
	}
	t.findRegisteredWhy()
	t.findHiddenReads()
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

// initCode gives a function with the initial values of the package-level variables: n = v for
// var n = v. It has the function literals of varCode too. It is nil if no variable has a value.
func (t *translator) initCode() *ast.FuncDecl {
	if t.initValues != nil {
		return t.initValues
	}
	t.initNames = map[*ast.Ident]bool{}
	var sets []ast.Stmt
	for _, f := range t.files {
		for _, d := range f.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok || g.Tok != token.VAR {
				continue
			}
			for _, s := range g.Specs {
				vs := s.(*ast.ValueSpec)
				if len(vs.Values) == 0 || len(vs.Names) == 1 && vs.Names[0].Name == "_" && identOf(vs.Values[0]) != nil {
					continue // _ = pkg.F runs nothing
				}
				as := &ast.AssignStmt{TokPos: vs.Names[0].Pos(), Tok: token.ASSIGN, Rhs: vs.Values}
				for _, name := range vs.Names {
					id := &ast.Ident{NamePos: name.Pos(), Name: name.Name}
					if o := t.info.Defs[name]; o != nil && name.Name != "_" {
						t.info.Uses[id] = o
						t.info.Types[id] = types.TypeAndValue{Type: o.Type()}
						t.initNames[id] = true
					}
					as.Lhs = append(as.Lhs, id)
				}
				sets = append(sets, as)
			}
		}
	}
	if len(sets) == 0 {
		return nil
	}
	t.initValues = t.codeOf(sets)
	return t.initValues
}

// usesInCode gives the identifiers of the code of the package and what they name: info.Uses
// without the names that initCode made, which are no use of a variable. Each loop over the uses
// takes this one, since initCode can run before it.
func (t *translator) usesInCode() iter.Seq2[*ast.Ident, types.Object] {
	return func(yield func(*ast.Ident, types.Object) bool) {
		for id, o := range t.info.Uses {
			if !t.initNames[id] && !yield(id, o) {
				return
			}
		}
	}
}

// litCode gives a function with the function literals lits as its body.
func (t *translator) litCode(lits []*ast.FuncLit) *ast.FuncDecl {
	var list []ast.Stmt
	for _, lit := range lits {
		list = append(list, &ast.ExprStmt{X: lit})
	}
	return t.codeOf(list)
}

// codeOf gives a function with the statements list as its body.
func (t *translator) codeOf(list []ast.Stmt) *ast.FuncDecl {
	body := &ast.BlockStmt{Lbrace: list[0].Pos(), List: list, Rbrace: list[len(list)-1].End()}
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

// usesNodes records in u that the code can read and write the nodes of the package p of the
// program itself, and not by a call of a function of p (issue #1876).
func (t *translator) usesNodes(u *stateUse, p *types.Package) {
	if m := t.depModelOfPkg(p); m.err == nil && len(m.slots) > 0 {
		u.uses, u.deps[p.Path()], u.changes[p.Path()] = true, p, true
	}
}

// importsWithNodes gives the other packages of the program that have a //lean:heap type and that
// this one imports, directly or not: a value in an interface can have a node of each.
func (t *translator) importsWithNodes() []*types.Package {
	if t.nodeImports == nil {
		out := []*types.Package{}
		for _, p := range t.programImports() {
			if len(t.depMarked(p)) > 0 {
				out = append(out, p)
			}
		}
		t.nodeImports = &out
	}
	return slices.Clone(*t.nodeImports)
}

// depMarked gives the names of the //lean:heap types of p, another package of the program. It asks
// for the model only if p can have one: the analysis of a dependency must not translate what that
// imports, which can take an hour and all the memory (issues #1966 and #1970).
func (t *translator) depMarked(p *types.Package) map[string]bool {
	if !t.opts.mayHaveNodes(p.Path()) {
		return nil
	}
	return t.depModelOfPkg(p).marked
}

// mayHaveNodes tells if the source of the package has a //lean:heap line, or the source of a
// package that it imports, directly or not: it can have a copy of the nodes of that one
// (copynodes.go).
func (o *Options) mayHaveNodes(path string) bool {
	if has, ok := o.nodeText[path]; ok {
		return has
	}
	o.nodeText[path] = false // a cycle that go list would reject cannot loop
	srcs, err := o.readPackage(path)
	has := err == nil && slices.ContainsFunc(slices.Collect(maps.Values(srcs)), func(b []byte) bool { return bytes.Contains(b, []byte("//lean:heap")) })
	for _, q := range o.goPackages[path].Imports {
		has = has || !isStdPath(q) && o.mayHaveNodes(q)
	}
	o.nodeText[path] = has
	return has
}

// depNodesIn gives the other packages of the program whose nodes a value of type ty reaches, also
// through the fields that only its own package can use: reflect, and a print, can use them too.
func (t *translator) depNodesIn(ty types.Type) (out []*types.Package) {
	seen := map[types.Type]bool{}
	var walk func(ty types.Type)
	walk = func(ty types.Type) {
		if ty == nil || seen[ty] {
			return
		}
		seen[ty] = true
		if n := t.nodeType(ty); n != nil && n.Obj().Pkg() != t.pkg {
			out = append(out, n.Obj().Pkg())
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
			for f := range u.Fields() {
				walk(f.Type())
			}
		case *types.Tuple:
			for v := range u.Variables() {
				walk(v.Type())
			}
		}
	}
	walk(ty)
	return out
}

// bodyState gives what the body of fd itself does.
func (t *translator) bodyState(fd *ast.FuncDecl) *stateUse {
	u := newStateUse()
	u.eff = t.bodyEffect(fd.Body, true)
	b := t.newBodyFlow(fd)
	u.late, u.lateResult = len(b.late) > 0, b.lateLocals()
	u.waited, u.recovers, u.reads = b.waitedWrites(), b.recovers(), len(namesIn(fd, "reads")) > 0
	early, any := b.endsEarly()
	u.early, u.recovers = early, u.recovers || any
	if fd.Recv != nil {
		u.recv = t.paramUse(t.funcObj(fd), 0)
		u.args = t.argUses(t.funcObj(fd))
	}
	skip, called := map[ast.Expr]bool{}, map[ast.Expr]bool{}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			return true
		}
		if e, ok := n.(ast.Expr); ok {
			t.usesFuncs(u, e, skip)
		}
		u.input = u.input || b.readsUnseen(n) || b.readsOther(n)
		u.uses = u.uses || t.heapDirect(n)
		if e, ok := n.(ast.Expr); ok {
			if n := t.depNode(t.info.TypeOf(e)); n != nil { // a promoted field has its path (embed.go)
				t.usesNodes(u, n.Obj().Pkg())
			}
		}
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
				u.globals[globalVar{v.Pkg().Path(), v.Name()}] = true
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
			called[ast.Unparen(n.Fun)] = true
			t.argsState(u, n)
			u.thrown = u.thrown || b.writesRecovered(n)
		case *ast.SelectorExpr:
			if s := t.info.Selections[n]; s != nil && s.Kind() == types.MethodVal && !called[n] {
				// f := x.M: the call f() does not show x, so it counts here.
				t.argsState(u, &ast.CallExpr{Fun: n})
			}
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
		// (checkHeapUses). A function of the library that is one does (#1166).
		if tv.IsBuiltin() || !t.canBeLibrary(c.Fun) {
			return
		}
	} else if fn.Pkg() == nil || fn.Pkg() == t.pkg && !t.libraryBehind(fn) {
		return
	}
	args := c.Args
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil {
		args = append([]ast.Expr{sel.X}, args...)
	}
	if fn != nil && t.opaqueMethod(fn) {
		fn = nil // any function of the library, or of a package that this one does not see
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
		nodes := t.depNodesIn(ty)
		if hidden {
			nodes = t.importsWithNodes()
		}
		if fn != nil && t.isDep(fn.Pkg()) {
			u.given[fn.Origin()] = append(u.given[fn.Origin()], stores...)
			u.givenDeps[fn.Origin()] = append(u.givenDeps[fn.Origin()], nodes...)
			continue
		}
		for _, p := range nodes {
			t.usesNodes(u, p)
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

// opaqueMethod tells if fn is a method of an interface of the program that a value of the
// standard library, or of any package of the program, can be in. For an interface of another
// package it is always true: that package can give a *json.Decoder as a dep.Decoder.
func (t *translator) opaqueMethod(fn *types.Func) bool {
	recv := fn.Type().(*types.Signature).Recv()
	return recv != nil && types.IsInterface(recv.Type()) && (t.isDep(fn.Pkg()) || t.libraryBehind(fn))
}

// canBeLibrary tells if the function value fun can be a function or a method of the
// standard library, or of a package that this one does not see: a value of the type of fun
// is in the code of the package (f := json.Unmarshal), or the program has other packages.
func (t *translator) canBeLibrary(fun ast.Expr) bool {
	if _, isLit := ast.Unparen(fun).(*ast.FuncLit); isLit {
		return false
	}
	if fn, ok := t.info.Uses[identOf(ast.Unparen(fun))].(*types.Func); ok && t.libraryBehind(fn) {
		return true // D.Decode(d, p)
	}
	if t.libraryValues == nil {
		t.libraryValues = &[]types.Type{}
		for _, f := range t.files {
			called := map[ast.Expr]bool{}
			ast.Inspect(f, func(n ast.Node) bool {
				e, ok := n.(ast.Expr)
				if !ok {
					return true
				}
				if c, ok := e.(*ast.CallExpr); ok {
					called[ast.Unparen(c.Fun)] = true
				}
				id := identOf(e) // of json.Unmarshal, both the selector and its Sel
				if fn, ok := t.info.Uses[id].(*types.Func); ok && !called[e] && (t.isStd(fn) || t.libraryBehind(fn)) {
					if sel, ok := e.(*ast.SelectorExpr); ok {
						called[sel.Sel] = true
					}
					*t.libraryValues = append(*t.libraryValues, t.typeOf(e))
				} else if sel, ok := e.(*ast.SelectorExpr); ok {
					called[sel.Sel] = true
				}
				return true
			})
		}
	}
	sig := t.typeOf(fun).Underlying()
	return len(t.programImports()) > 0 || slices.ContainsFunc(*t.libraryValues, func(ty types.Type) bool {
		return ty != nil && types.Identical(ty.Underlying(), sig)
	})
}

// libraryBehind tells if fn is a method of an interface of this package that a value of the
// standard library, or of another package of the program, can be in: then a call of fn can run
// code that this package does not have.
func (t *translator) libraryBehind(fn *types.Func) bool {
	recv := fn.Type().(*types.Signature).Recv()
	if fn.Pkg() != t.pkg || recv == nil {
		return false
	}
	iface, ok := recv.Type().Underlying().(*types.Interface)
	if !ok {
		return false
	}
	if out, ok := t.behind[fn]; ok {
		return out
	}
	// can tells if a value of type ty can be in the interface, with a method of another package.
	can := func(ty types.Type) bool {
		for _, ty := range []types.Type{ty, types.NewPointer(ty)} {
			m, _, _ := types.LookupFieldOrMethod(ty, false, t.pkg, fn.Name())
			n, _ := types.Unalias(ty).(*types.Named)
			generic := n != nil && n.TypeParams().Len() > n.TypeArgs().Len()
			if m, ok := m.(*types.Func); ok && m.Pkg() != t.pkg && (generic || types.Implements(ty, iface)) {
				return true
			}
		}
		return false
	}
	out := false
	for _, p := range t.programImports() {
		for _, n := range p.Scope().Names() {
			tn, ok := p.Scope().Lookup(n).(*types.TypeName)
			out = out || ok && can(tn.Type())
		}
	}
	for e, tv := range t.info.Types {
		if out {
			break
		}
		if a, ok := e.(*ast.TypeAssertExpr); ok && a.Type != nil && types.Identical(t.typeOf(a.Type).Underlying(), iface) {
			out = true // the value can have a type that no expression has
		}
		out = out || tv.Type != nil && (tv.IsValue() || tv.IsType()) && !isTypeParam(tv.Type) && can(tv.Type)
	}
	if t.behind == nil {
		t.behind = map[*types.Func]bool{}
	}
	t.behind[fn] = out
	return out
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
	typesInFields(ty, func(types.Type, *types.Var) bool { return true }, visit)
}

// typesInFields is typesIn without the fields of a struct type for which field is false.
func typesInFields(ty types.Type, field func(types.Type, *types.Var) bool, visit func(types.Type)) {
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
				if field(ty, u.Field(i)) {
					walk(u.Field(i).Type())
				}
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
// also through another one, and also one that only a body names (importsOf, issue #1422).
func (t *translator) programImports() []*types.Package {
	if t.progImports != nil {
		return *t.progImports
	}
	out := slices.DeleteFunc(slices.Clone(t.importsOf(t.pkg)), func(p *types.Package) bool { return !t.isDep(p) })
	out = slices.Clip(out)
	t.progImports = &out
	return out
}
