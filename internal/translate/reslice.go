package translate

import (
	"go/ast"
	"go/types"
	"maps"
	"slices"
)

// A slice expression can have an upper bound that is more than the length.
//
// Go allows s[:n] with len(s) < n <= cap(s) and the model has no capacity, so
// the model does not know if Go returns a slice or panics. It stops with
// GoError.pastLen, which is not a panic: no contract permits it and no
// recover() catches it, so each proof shows that n <= len(s), also in a
// function with //lean:may_panic (GoError.mayPanic). If the model panicked
// there, a contract with //lean:may_panic could prove "result == 99" about a
// function that returns 3 (issues #400 and #407).
//
// That needs a model that passes the error on. A direct call of a function or
// of a method does. A function value or a method that the standard library
// calls does not always (GoM.valueD, sortBy), and go2lean does not follow
// where a function value or an interface goes, so these stay errors
// (hiddenReslices).

// checkReslice rejects, in a function whose contract or whose deferred
// recover permits a panic, a use of a slice expression whose error the model
// can lose.
func (f *funcCtx) checkReslice() {
	t := f.t
	reads := f.checkReads()
	why := t.toleratesPanic(f.fd)
	if why == "" {
		return
	}
	t.capTainted()
	bad := t.hiddenReslices(f.fd.Body, func(u types.Object) bool { return t.capHidden[u] || t.capDepHidden(u) })
	for _, h := range bad {
		if reads[h.node] {
			continue
		}
		if h.obj == nil && t.anyMapOp(h.node) {
			t.unsupportedFix(h.node, "an operation on a map with an any key, in a function literal or a goroutine of a function with "+why,
				"an operation on a map with an any key can stop with an outcome that no contract permits (issue #340); the model can lose it in a function value, so "+why+" would let a contract prove a false postcondition",
				"Put the operation in a function that is called directly")
			continue
		}
		if h.obj == nil {
			t.unsupportedFix(h.node, "a slice expression with an upper bound that can be more than the length, in a function literal or a goroutine of a function with "+why,
				"Go allows an upper bound up to cap(s) and the model has no capacity; the model can lose the error of a function value, so "+why+" would let a contract prove a false postcondition (issue #400)",
				"Put the slice expression in a function that is called directly, or use len(s) as the upper bound")
			continue
		}
		t.unsupportedFix(h.node, "a use of "+h.obj.Name()+" in a function with "+why+", which reaches a slice expression with an upper bound that can be more than the length, or an operation on a map with an any key",
			h.obj.Name()+" (or a function that it uses) slices a slice up to a bound that Go allows up to cap(s), and the model has no capacity, or it uses a map[any]V (issue #340) or calls a method of an error as an interface (issue #1630); the model can lose the error of a function value and of a method that an interface or the standard library calls, so "+why+" would let a contract prove a false postcondition (issue #407)",
			"Call the function with the slice expression directly, or change it to use len(s) as the upper bound")
	}
}

// hiddenReslice is a use of a slice expression that badReslices finds, or of
// obj, which reaches one, where the model can lose its error.
type hiddenReslice struct {
	node ast.Node
	obj  types.Object // nil for the slice expression itself
}

// hiddenReslices gives the uses in n that are not a slice expression or a
// direct call in the statements of n: those in a function literal or a go
// statement, a function as a value, a package-level variable, a call of an
// interface method, and a call of the standard library that calls a method. It also gives each use of an
// object for which reaches is true.
func (t *translator) hiddenReslices(n ast.Node, reaches func(types.Object) bool) []hiddenReslice {
	var out []hiddenReslice
	var walk func(n ast.Node, inside bool)
	walk = func(n ast.Node, inside bool) {
		called := map[ast.Node]bool{} // the names of the functions that a call calls
		ast.Inspect(n, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit:
				if !inside {
					walk(n.Body, true)
					return false
				}
			case *ast.GoStmt:
				if !inside {
					walk(n.Call, true)
					return false
				}
			case *ast.SliceExpr:
				if inside && t.badReslice(n) {
					out = append(out, hiddenReslice{node: n})
				}
			}
			if inside && n != nil && t.anyMapOp(n) {
				out = append(out, hiddenReslice{node: n})
			}
			switch n := n.(type) {
			case *ast.CallExpr:
				fun := ast.Unparen(n.Fun)
				switch x := fun.(type) {
				case *ast.IndexExpr:
					fun = x.X
				case *ast.IndexListExpr:
					fun = x.X
				}
				if id := identOf(fun); id != nil && !inside {
					fn, ok := t.info.Uses[id].(*types.Func)
					called[id] = ok && (fn.Signature().Recv() == nil || !types.IsInterface(fn.Signature().Recv().Type()))
				}
			}
			for _, u := range t.capUsesIn(n) {
				if reaches(u) || !called[n] && t.capReaches(u) {
					out = append(out, hiddenReslice{n, u})
					break
				}
			}
			return true
		})
	}
	walk(n, false)
	return out
}

// badReslices gives the slice expressions in n on a slice whose upper bound
// is not len of the slice, 0 or absent.
func (t *translator) badReslices(n ast.Node) []*ast.SliceExpr {
	var out []*ast.SliceExpr
	ast.Inspect(n, func(n ast.Node) bool {
		if se, ok := n.(*ast.SliceExpr); ok && t.badReslice(se) {
			out = append(out, se)
		}
		return true
	})
	return out
}

// badReslice tells if the upper bound of se, a slice expression on a slice, is
// not len of the slice, 0 or absent.
func (t *translator) badReslice(se *ast.SliceExpr) bool {
	if _, ok := t.typeOf(se.X).Underlying().(*types.Slice); !ok {
		return false // a string or an array: the capacity is the length
	}
	bound := se.High
	if se.Slice3 {
		bound = se.Max
	}
	return bound != nil && !t.isLenOf(bound, se.X) && !t.isZeroConst(bound)
}

// capTainted computes, once, the functions of the package that reach a slice
// expression that badReslices finds, an operation on a map[any]V (anymap.go), or assembly with a //lean:reads line
// (capTaint), and those that reach one where the model can lose its error
// (capHidden, see taintFrom).
func (t *translator) capTainted() {
	if t.capTaint != nil {
		return
	}
	t.findReadTaint()
	t.capTaint = t.taintFrom(func(n ast.Node) bool {
		return len(t.badReslices(n)) > 0 || t.makesErrCond(n) || t.hasAnyMapOp(n) || t.asserts.stops(n)
	}, t.capDepTainted)
	maps.Copy(t.capTaint, t.readTaint)
	none := func(types.Object) bool { return false }
	t.capHidden = t.taintFrom(func(n ast.Node) bool { return len(t.hiddenReslices(n, none)) > 0 }, t.capDepHidden)
}

// findReadTaint computes readTaint: the functions that reach assembly with a
// //lean:reads line. A call that breaks the requires lines of the assembly can
// write the parameter, and the model of it does not say so. It can be
// GoError.pastLen (lowerAsm), so a proof must show that there is no such call, also
// with //lean:may_panic. checkReads rejects the calls that have no proof.
func (t *translator) findReadTaint() {
	asm := map[types.Object]bool{}
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		asm[fn] = len(namesIn(fd, "reads")) > 0
	})
	reaches := func(u types.Object) bool { return asm[u] || u.Pkg() != t.pkg && t.reachesReads(u) }
	t.readTaint = t.taintFrom(func(n ast.Node) bool { return t.usesOne(n, reaches) }, reaches)
	for fn, ok := range asm {
		if ok {
			t.readTaint[fn] = true
		}
	}
}

// usesOne tells if the code n uses a declaration for which is is true.
func (t *translator) usesOne(n ast.Node, is func(types.Object) bool) (found bool) {
	ast.Inspect(n, func(n ast.Node) bool {
		found = found || slices.ContainsFunc(t.capUsesIn(n), is)
		return !found
	})
	return found
}

// checkReads rejects code that can run assembly with a //lean:reads line where no
// proof shows that the call keeps to its requires lines: the body of a
// //lean:trusted function, and a function value, which such a body can call. It gives
// the uses that it rejects.
func (f *funcCtx) checkReads() map[ast.Node]bool {
	t := f.t
	bad := map[ast.Node]bool{}
	const why = "//lean:reads says nothing of a call that breaks the requires lines of the assembly, and no proof shows that there is none "
	if u := t.trustedState(f.fd); u != nil {
		if u.reads && len(namesIn(f.fd, "reads")) == 0 {
			t.unsupportedFix(f.fd.Name, "the //lean:trusted function "+f.fd.Name.Name+", which can run assembly with a //lean:reads line",
				why+"in the body of the //lean:trusted function "+f.fd.Name.Name+", which can run it",
				"Remove //lean:trusted from this function, or //lean:reads from the assembly")
		}
		return bad
	}
	t.capTainted()
	for _, h := range t.hiddenReslices(f.fd.Body, func(types.Object) bool { return false }) {
		if h.obj != nil && slices.ContainsFunc(t.capUsesIn(h.node), t.reachesReads) {
			bad[h.node] = true
			t.unsupportedFix(h.node, "a use of "+h.obj.Name()+" in a function value, a goroutine or a call through an interface, which can run assembly with a //lean:reads line",
				why+"in a function value, a goroutine or a call through an interface, and "+h.obj.Name()+" can run it there",
				"Call the function directly")
		}
	}
	return bad
}

// checkReadVars rejects the package-level variables of which a function that can run
// assembly with a //lean:reads line, or code that it names, can give the memory away. Code
// that has no proof can call the function too, with an argument that breaks its requires
// lines: code that is left out of the model, or of a package that imports this one. The
// assembly could then write the variable, and the model has one value for it.
func (t *translator) checkReadVars(decls []*ast.GenDecl) {
	t.findReadTaint()
	// These can only read the variable, if they do not keep it (mayExposeStorage).
	reads := map[types.Object]bool{}
	t.eachFunc(func(_ *ast.FuncDecl, fn *types.Func) { reads[fn] = !t.reachesReads(fn) })
	given := map[types.Object]string{}
	named := t.namedFrom(func(d scopeDecl) bool { return t.usesOne(d.node, t.reachesReads) })
	for _, d := range t.scope.decls {
		if !named[d.obj] {
			continue
		}
		var stack []ast.Node
		ast.Inspect(d.node, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if id, ok := n.(*ast.Ident); ok {
				if v, ok := t.info.Uses[id].(*types.Var); ok && isGlobalVar(v) && given[v] == "" && t.mayExposeStorage(id, stack, reads, nil) {
					given[v] = d.obj.Name()
				}
			}
			stack = append(stack, n)
			return true
		})
	}
	for _, d := range decls {
		for _, s := range d.Specs {
			vs := s.(*ast.ValueSpec)
			for _, id := range vs.Names {
				if by := given[t.info.Defs[id]]; by != "" && !t.stateRejected[vs] {
					t.unsupportedFix(vs, "a package-level variable that assembly with a //lean:reads line can get",
						"the package-level variable "+id.Name+", whose memory "+by+" can give to assembly with a //lean:reads line: a call with no proof can break the requires lines, and then the assembly can write it",
						"Give the assembly a copy in a local variable")
					t.stateRejected[vs] = true
				}
			}
		}
	}
}

// checkFirstReads rejects init functions and first values of package-level variables that
// can run assembly with a //lean:reads line. No proof covers them (checkReads). The error
// is for the package: the write of such a call can reach a variable in any way.
func (t *translator) checkFirstReads() {
	for _, d := range t.scope.decls {
		if isInit(d) && t.usesOne(d.node, t.reachesReads) {
			what := "the first value of " + d.obj.Name()
			if _, ok := d.node.(*ast.FuncDecl); ok {
				what = "an init function"
			}
			t.unsupportedFix(d.node, "assembly with a //lean:reads line in an init function or a first value",
				"//lean:reads says nothing of a call that breaks the requires lines of the assembly, and no proof shows that there is none in "+what+", which can run it",
				"Remove //lean:reads from the assembly, or call it later")
		}
	}
}

// reachesReads tells if the declaration u, of this package or another one of the
// program, is in readTaint.
func (t *translator) reachesReads(u types.Object) bool {
	if u.Pkg() != nil && u.Pkg() != t.pkg {
		m := t.capDepModel(u)
		return m != nil && m.readTaint[funcKey(u.(*types.Func))]
	}
	return t.readTaint[u]
}

// declGraph computes, once, the declarations of the package (functions,
// methods and package-level variables) with a body that the model
// translates, and which of them use which: a use of a method of an
// interface reaches each method of that name; a use of a type reaches its
// methods that a standard library function calls. A //lean:trusted function
// has no translated body.
func (t *translator) declGraph() {
	if t.declNodes != nil {
		return
	}
	nodes := map[types.Object]ast.Node{}
	typeMethods := map[types.Object][]types.Object{}
	for _, f := range t.files {
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				obj := t.info.Defs[d.Name]
				if obj == nil || d.Body == nil || docHas(d.Doc, "//lean:trusted") || t.defDirective(d) != nil {
					continue
				}
				nodes[obj] = d
				if d.Recv != nil {
					if sig, ok := obj.Type().(*types.Signature); ok && sig.Recv() != nil {
						rt := sig.Recv().Type()
						if p, ok := rt.(*types.Pointer); ok {
							rt = p.Elem()
						}
						if n, ok := types.Unalias(rt).(*types.Named); ok {
							typeMethods[n.Obj()] = append(typeMethods[n.Obj()], obj)
						}
					}
				}
			case *ast.GenDecl:
				for _, sp := range d.Specs {
					if vs, ok := sp.(*ast.ValueSpec); ok {
						for _, n := range vs.Names {
							if obj := t.info.Defs[n]; obj != nil {
								nodes[obj] = vs
							}
						}
					}
				}
			}
		}
	}
	t.capTypeMethods = typeMethods
	users := map[types.Object][]types.Object{}   // used -> the declarations that use it
	depUses := map[types.Object][]types.Object{} // declaration -> the functions of other packages that it uses
	for obj, node := range nodes {
		body := node
		if fd, ok := node.(*ast.FuncDecl); ok {
			body = fd.Body // not the receiver, which names the type of its own methods
		}
		ast.Inspect(body, func(n ast.Node) bool {
			for _, u := range t.capUsesIn(n) {
				if _, ok := nodes[u]; ok {
					users[u] = append(users[u], obj)
				}
				if u.Pkg() != nil && u.Pkg() != t.pkg {
					depUses[obj] = append(depUses[obj], u)
				}
			}
			return true
		})
	}
	t.declNodes, t.declUsers, t.declDepUses = nodes, users, depUses
}

// taintFrom gives the declarations of the package (see declGraph) that
// reach a node where seed holds: those that contain one, those that use a
// function of another package of the program where dep holds, and each
// declaration that uses a tainted one.
func (t *translator) taintFrom(seed func(ast.Node) bool, dep func(types.Object) bool) map[types.Object]bool {
	t.declGraph()
	taint := map[types.Object]bool{}
	var queue []types.Object
	for obj, node := range t.declNodes {
		tainted := seed(node)
		for _, u := range t.declDepUses[obj] {
			if tainted {
				break
			}
			tainted = dep(u)
		}
		if tainted {
			taint[obj] = true
			queue = append(queue, obj)
		}
	}
	for len(queue) > 0 {
		o := queue[0]
		queue = queue[1:]
		for _, u := range t.declUsers[o] {
			if !taint[u] {
				taint[u] = true
				queue = append(queue, u)
			}
		}
	}
	return taint
}

// stdCalled are the methods that a function of the standard library can call
// on a value that it is given.
var stdCalled = map[string]bool{"Less": true, "Swap": true, "Len": true, "Error": true, "String": true,
	"Unwrap": true, "Is": true, "As": true, "Read": true, "Write": true, "ReadByte": true,
	"WriteByte": true, "WriteString": true, "Format": true}

// capUses gives the declarations of the package that the identifier id uses:
// a function, a method, or a variable; or a function of another package of the
// program. A use of a method of an interface of the package is a use of each
// method of that name in the package. With an interface of another package, it is
// one of each in the program: other packages can have the types of its values.
// So is a use of the Error method of the type error.
func (t *translator) capUses(id *ast.Ident) []types.Object {
	switch u := t.info.Uses[id].(type) {
	case *types.Func:
		u = u.Origin()
		own := u.Pkg() == t.pkg || t.isDep(u.Pkg())
		if recv := u.Signature().Recv(); recv != nil && types.IsInterface(recv.Type()) && (own || u.Pkg() == nil) {
			return t.interfaceMethods(u.Name(), u.Pkg() == t.pkg)
		}
		if own {
			return []types.Object{u}
		}
	case *types.Var:
		if u.Pkg() == t.pkg {
			return []types.Object{u.Origin()}
		}
	}
	return nil
}

// interfaceMethods gives the methods of the program that a call of the method with
// the name of an interface can run. With own the interface is one of this package:
// only a struct of the package can be a value of it.
func (t *translator) interfaceMethods(name string, own bool) (out []types.Object) {
	for _, m := range t.namedMethods(name) {
		if m.Pkg() == t.pkg || !own && t.isDep(m.Pkg()) {
			out = append(out, m)
		}
	}
	return out
}

// capUsesIn is capUses for a node of a body: an identifier; a method that an
// interface of the program has from one of the standard library, as in
// interface{ fmt.Stringer }; or a call of a function of the standard library,
// which can call the methods that the
// standard library calls (stdCalled) on its arguments: sort.Sort(byLen(x))
// calls Less, fmt.Sprintf("%v", x) calls String, and json.Marshal(x) calls
// MarshalText.
func (t *translator) capUsesIn(n ast.Node) []types.Object {
	switch n := n.(type) {
	case *ast.Ident:
		return t.capUses(n)
	case *ast.SelectorExpr:
		m, ok := t.info.Uses[n.Sel].(*types.Func)
		if !ok || m.Pkg() == nil || m.Pkg() == t.pkg || t.isDep(m.Pkg()) || m.Signature().Recv() == nil || !types.IsInterface(m.Signature().Recv().Type()) {
			return nil
		}
		nm, ok := types.Unalias(t.typeOf(n.X)).(*types.Named)
		if ok && nm.Obj().Pkg() != t.pkg && !t.isDep(nm.Obj().Pkg()) {
			return nil // the model has no methods for a value of an interface of the library
		}
		return t.interfaceMethods(m.Name(), ok && nm.Obj().Pkg() == t.pkg && types.IsInterface(nm))
	case *ast.CallExpr:
		fn := t.callee(n)
		if fn == nil || fn.Pkg() == nil || fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
			return nil
		}
		var out []types.Object
		if m := t.json.marshalText[n]; m != nil {
			out = append(out, m.Origin())
		}
		for _, a := range n.Args {
			ty := types.Unalias(t.typeOf(a))
			if p, ok := ty.(*types.Pointer); ok {
				ty = types.Unalias(p.Elem())
			}
			if nm, ok := ty.(*types.Named); ok {
				for _, m := range t.capTypeMethods[nm.Obj()] {
					if stdCalled[m.Name()] {
						out = append(out, m)
					}
				}
			}
		}
		return out
	}
	return nil
}

// capReaches tells whether the declaration u is tainted.
func (t *translator) capReaches(u types.Object) bool {
	if u.Pkg() != nil && u.Pkg() != t.pkg {
		return t.capDepTainted(u)
	}
	return t.capTaint[u]
}

// capDepTainted tells whether u, a function of another package of the
// program, reaches a slice expression that badReslices finds.
func (t *translator) capDepTainted(u types.Object) bool {
	m := t.capDepModel(u)
	return m != nil && m.capTaint[funcKey(u.(*types.Func))]
}

// capDepHidden is capDepTainted for one where the model can lose the error.
func (t *translator) capDepHidden(u types.Object) bool {
	m := t.capDepModel(u)
	return m != nil && m.capHidden[funcKey(u.(*types.Func))]
}

// capDepModel gives the model of the other package of the program that has the
// function u, or nil.
func (t *translator) capDepModel(u types.Object) *depModel {
	f, ok := u.(*types.Func)
	if !ok || !t.isDep(u.Pkg()) {
		return nil
	}
	if m := t.depModelOf(f); m.err == nil {
		return m
	}
	return nil
}

// taintNames gives the functions of a set of taintFrom by funcKey, for the
// packages that use this one (see depModel).
func taintNames(taint map[types.Object]bool) map[string]bool {
	out := map[string]bool{}
	for obj := range taint {
		if f, ok := obj.(*types.Func); ok {
			out[funcKey(f)] = true
		}
	}
	return out
}

// isLenOf tells whether e is len(x), with no call inside x.
func (t *translator) isLenOf(e, x ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) != 1 || hasCall(t.info, x) {
		return false
	}
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	if _, ok := t.info.Uses[id].(*types.Builtin); !ok || id.Name != "len" {
		return false
	}
	return types.ExprString(ast.Unparen(c.Args[0])) == types.ExprString(ast.Unparen(x))
}

// isZeroConst tells whether e is the constant 0.
func (t *translator) isZeroConst(e ast.Expr) bool {
	tv, ok := t.info.Types[e]
	return ok && tv.Value != nil && tv.Value.String() == "0"
}
