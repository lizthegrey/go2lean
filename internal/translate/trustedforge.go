package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// Pointers that a //lean:trusted function makes from a number (issue #910).
//
// go2lean follows the memory of the arguments of a trusted function by the types. A number
// has no memory. So if one trusted function gives an address as a number, and another one
// makes a pointer from it, the model does not see that the second one can write the memory of
// the first. The first one alone does no harm, and code that hashes or prints an address, or
// that reads the header of a slice, is one. So the second one is the error:
//
//   - unsafe.Pointer(u) for a number u, unless u comes from a pointer in the same function,
//     as in unsafe.Pointer(uintptr(p) + 8);
//   - (*T)(unsafe.Pointer(&a)) for a type T with a pointer where a has a number, or the other
//     way round if the code can write through it: see trustedlayout.go;
//   - an offset from a nil pointer: unsafe.Add(nil, a) is a.
//
// A write of the bytes of a string is an error in the same way: *(*string)(unsafe.Pointer(&s))
// has the memory of s, and the model gives a string no memory.
//
// A function value that the trusted function did not make can be each function of the program
// with that type, so one that makes a pointer from a number is an error too.

// forged is a place that makes a pointer from a number, or that writes the bytes of a string.
type forged struct {
	at   string // its position, or ""
	why  string
	text bool // the bytes of a string
}

// checkTrustedForge rejects a trusted function that can make a pointer from a number.
func (f *funcCtx) checkTrustedForge() {
	t := f.t
	g := t.forges(t.funcObj(f.fd))
	if g.why == "" {
		return
	}
	if g.text {
		what := "the //lean:trusted function " + f.fd.Name.Name + " can write the bytes of a string"
		t.unsupportedFix(f.fd, what,
			what+" ("+g.why+" at "+g.at+"): the string can have the memory of a slice, and the model does not see that the slice changes (issue #910)",
			"Write the slice. A function that only reads the bytes of unsafe.StringData is accepted.")
		return
	}
	what := "the //lean:trusted function " + f.fd.Name.Name + " can make a pointer from a number"
	t.unsupportedFix(f.fd, what,
		what+" ("+g.why+" at "+g.at+"): the model does not know which memory has that address, so it does not see a write there (issue #910)",
		"Give the function the pointer or the slice. A number that comes from a pointer in the same function is accepted: unsafe.Pointer(uintptr(p) + n). So is memory that has pointers and numbers at the same places in both types, and a type without pointers that the code only reads through.")
}

// forges gives a place in fn, or in a function of the program that it can run, that makes a
// pointer from a number.
func (t *translator) forges(fn *types.Func) forged {
	if t.forging == nil {
		t.forging = map[*types.Func]forged{}
		t.forgingSigs = map[string]forged{}
		t.findTextBytes()
		names := map[*types.Func][]*types.Func{}
		values := map[*types.Func][]string{} // the types of the function values that each one has
		var order []*types.Func              // so that the message is the same in each run
		add := func(fn *types.Func, body ast.Node, src map[types.Object][]ast.Expr) {
			t.forging[fn], names[fn], values[fn] = t.forgesHere(body, src)
			order = append(order, fn)
		}
		lits := func(root ast.Node, src map[types.Object][]ast.Expr) {
			ast.Inspect(root, func(n ast.Node) bool {
				if lit, ok := n.(*ast.FuncLit); ok {
					add(types.NewFunc(lit.Pos(), t.pkg, "", t.typeOf(lit).Underlying().(*types.Signature)), lit.Body, src)
				}
				return true
			})
		}
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if fd.Body == nil {
				return // assembly: see docs/trust.md
			}
			src := t.valueSources(fd)
			add(fn, fd.Body, src)
			lits(fd.Body, src)
		})
		if fd := t.varCode(); fd != nil {
			lits(fd.Body, t.valueSources(fd))
		}
		for _, p := range t.programImports() {
			if !t.isDep(p) {
				continue
			}
			d := t.depFactsOf(p)
			if d.forges == nil {
				t.forgingSigs[""] = forged{at: p.Path(), why: "a function of a package that go2lean cannot read"}
			}
			for sig, g := range d.forgeSigs {
				if t.forgingSigs[sig].why == "" {
					t.forgingSigs[sig] = g
				}
			}
		}
		for changed := true; changed; {
			changed = false
			for _, fn := range order {
				g := t.forging[fn]
				if key := funcType(fn.Type()); g.why != "" && t.forgingSigs[key].why == "" {
					t.forgingSigs[key], changed = g, true
				}
			}
			for _, fn := range order {
				if t.forging[fn].why != "" {
					continue
				}
				for _, ty := range values[fn] {
					g := t.forgingSigs[ty]
					if g.why == "" {
						g = t.forgingSigs[""]
					}
					if g.why != "" {
						t.forging[fn], changed = g, true
						break
					}
				}
				if t.forging[fn].why != "" {
					continue
				}
				for _, g := range names[fn] {
					if t.forging[g].why != "" {
						t.forging[fn], changed = t.forging[g], true
						break
					}
				}
			}
		}
	}
	return t.forging[fn.Origin()]
}

// funcType gives a name to the type of a function, which is the same in each package. It is ""
// for a generic function, which can have each type.
func funcType(ty types.Type) string {
	sig := ty.Underlying().(*types.Signature)
	if sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0 || hasTypeParam(sig, map[types.Type]bool{}) {
		return ""
	}
	name := func(tup *types.Tuple) string {
		s := ""
		for v := range tup.Variables() {
			s += types.TypeString(types.Unalias(v.Type()), nil) + ","
		}
		return s
	}
	return fmt.Sprintf("func(%s %v) (%s)", name(sig.Params()), sig.Variadic(), name(sig.Results()))
}

// forgesHere is forges for the code of body itself, with the values src of its variables. It
// also gives the functions of the package that body names (a call of a method of an interface
// names each method with that name), and the types of the function values that it did not make.
func (t *translator) forgesHere(body ast.Node, src map[types.Object][]ast.Expr) (out forged, names []*types.Func, values []string) {
	found := func(n ast.Node, why string) {
		if out.why == "" {
			out = forged{at: t.shortPos(n.Pos()), why: why}
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok && t.textWrites[e] && out.why == "" {
			out = forged{at: t.shortPos(n.Pos()), why: "a use of its bytes that is not only a read", text: true}
		}
		return true
	})
	name := func(n ast.Node, fn *types.Func) {
		if fn = fn.Origin(); fn.Pkg() == t.pkg {
			names = append(names, fn)
		} else if fn.Pkg() != nil && t.isDep(fn.Pkg()) {
			if g, ok := t.depFactsOf(fn.Pkg()).forges[funcKey(fn)]; !ok {
				found(n, "a call of "+fn.Name()+", which go2lean cannot read,")
			} else if g.why != "" && out.why == "" {
				out = g
			}
		}
	}
	of := map[types.Type]bool{} // the types that values has the functions of
	made := func(e ast.Expr) bool {
		if _, ok := ast.Unparen(e).(*ast.FuncLit); ok {
			return true
		}
		_, ok := t.info.Uses[identOf(e)].(*types.Func)
		return ok || isNil(t.info, e)
	}
	parent := map[ast.Node]ast.Node{}
	var stack []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if len(stack) > 0 {
			parent[n] = stack[len(stack)-1]
		}
		stack = append(stack, n)
		return true
	})
	// see is for the code e, which sees the memory of the pointer p as a value of type to.
	// A number that becomes a pointer is the better message, so it comes first.
	var seen []func()
	see := func(e, p ast.Expr, to types.Type) {
		v := viewSame
		for _, m := range t.placesOf(p, src) {
			v = max(v, viewOf(m, to))
		}
		switch {
		case v == viewBad:
			seen = append(seen, func() { found(e, "a read of a pointer from memory that can have a number there") })
		case v == viewRead && !t.readsOnlyNumbers(e, body, parent):
			seen = append(seen, func() { found(e, "a use of memory that can write over a pointer there") })
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok && t.info.Types[e].IsValue() && !of[t.typeOf(e)] && !made(e) {
			id, ok := e.(*ast.Ident)
			if !ok || !t.each(id, src, map[types.Object]bool{}, made) {
				of[t.typeOf(e)] = true
				typesIn(t.typeOf(e), func(ty types.Type) {
					if sig, ok := ty.Underlying().(*types.Signature); ok {
						values = append(values, funcType(sig))
					}
				})
			}
		}
		switch n := n.(type) {
		case *ast.CallExpr:
			for _, m := range t.argMethods(n) {
				name(n, m)
			}
			if t.isUnsafeCall(n, "Add") && t.fromNil(n, src) {
				found(n, "an offset from a nil pointer")
			}
			if t.isUnsafeCall(n, "Slice") {
				// The memory after the first element can be another field.
				length := int64(1) << 40
				if v := t.info.Types[n.Args[1]].Value; v != nil {
					if i, ok := constant.Int64Val(constant.ToInt(v)); ok {
						length = i
					}
				}
				if p, ok := t.typeOf(n.Args[0]).Underlying().(*types.Pointer); ok {
					see(n, n.Args[0], types.NewArray(p.Elem(), length))
				}
			}
			if !t.info.Types[n.Fun].IsType() || len(n.Args) != 1 {
				break
			}
			from, to := t.typeOf(n.Args[0]), t.typeOf(n)
			switch {
			case isUnsafePointer(to) && isUintptr(from):
				if v := t.info.Types[n.Args[0]].Value; v != nil {
					if constant.Sign(v) != 0 {
						found(n, "unsafe.Pointer of a number") // an index can go anywhere from there
					}
				} else if !t.fromPointer(n.Args[0], src, map[types.Object]bool{}) {
					found(n, "unsafe.Pointer of a number")
				} else if t.fromNil(n.Args[0], src) {
					found(n, "an offset from a nil pointer")
				}
			case isUnsafePointer(from):
				if p, ok := to.Underlying().(*types.Pointer); ok {
					see(n, n.Args[0], p.Elem())
				} else if isTypeParam(to) {
					found(n, "a conversion of an unsafe.Pointer to a type parameter")
				}
			}
		case *ast.Ident:
			if lib := t.runsLibrary(n); lib != 0 {
				for _, r := range t.registered {
					if r.lib&lib != 0 {
						for _, m := range t.methodsOf(r.use) {
							name(n, m) // log.Print calls the Write that log.SetOutput got
						}
					}
				}
			}
			fn, ok := t.info.Uses[n].(*types.Func)
			if !ok {
				break
			}
			if fn.Pkg() != nil && fn.Pkg().Path() == "reflect" && fn.Name() == "NewAt" {
				found(n, "reflect.NewAt, which can see the memory with each type,")
			}
			if recv := fn.Type().(*types.Signature).Recv(); recv != nil && types.IsInterface(recv.Type()) {
				for _, m := range t.namedMethods(fn.Name()) {
					name(n, m)
				}
			} else {
				name(n, fn)
			}
		}
		return true
	})
	for _, f := range seen {
		f()
	}
	return out, names, values
}

// argMethods gives the methods of the program that the function of the call c can call because
// it gets a value that has them: Less in sort.Sort(x), or MarshalJSON in json.Marshal(x). If it
// gets an interface, the value can have each type.
func (t *translator) argMethods(c *ast.CallExpr) []*types.Func {
	if t.info.Types[c.Fun].IsType() {
		return nil // a conversion calls nothing
	}
	u := newStateUse()
	if fn := t.callee(c); fn != nil && t.isDep(fn.Pkg()) {
		// The other package does not know the types of this one.
		for _, a := range recvArgs(t, c) {
			if t.holdsInterface(t.typeOf(a)) {
				u.dynamic[anyMethod] = true
			}
			t.dynMethods(t.typeOf(a), func(m *types.Func) { u.calls[m] = true })
		}
	} else {
		t.argsState(u, c)
	}
	return t.methodsOf(u)
}

// methodsOf gives the functions of the program that code with the use u calls.
func (t *translator) methodsOf(u *stateUse) (out []*types.Func) {
	if len(u.dynamic) > 0 {
		t.namedMethods("") // finds them all
		for _, name := range slices.Sorted(maps.Keys(t.methodsNamed)) {
			if canCall(u.dynamic, name) {
				out = append(out, t.methodsNamed[name]...)
			}
		}
	}
	n := len(out)
	out = slices.AppendSeq(out, maps.Keys(u.calls))
	slices.SortFunc(out[n:], func(f, g *types.Func) int { return strings.Compare(f.FullName(), g.FullName()) })
	return out
}

// valueSources gives the values that the body of fd assigns to each local variable. A
// variable that gets a value in another way has a nil in the list.
func (t *translator) valueSources(fd *ast.FuncDecl) map[types.Object][]ast.Expr {
	out := map[types.Object][]ast.Expr{}
	if t.zeroVars == nil {
		t.zeroVars, t.steppedVars = map[types.Object]bool{}, map[types.Object]bool{}
	}
	add := func(l, r ast.Expr) {
		if id, ok := ast.Unparen(l).(*ast.Ident); ok {
			if o := t.info.ObjectOf(id); o != nil {
				out[o] = append(out[o], r)
			}
		}
	}
	params := func(fl *ast.FieldList) {
		if fl == nil {
			return
		}
		for _, f := range fl.List {
			for _, id := range f.Names {
				add(id, nil)
			}
		}
	}
	params(fd.Recv)
	params(fd.Type.Params)
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				switch {
				case n.Tok != token.ASSIGN && n.Tok != token.DEFINE:
					// u += 8 keeps what u is.
					if id, ok := ast.Unparen(l).(*ast.Ident); ok {
						t.steppedVars[t.info.ObjectOf(id)] = true
					}
				case len(n.Lhs) == len(n.Rhs):
					add(l, n.Rhs[i])
				default:
					add(l, nil)
				}
			}
		case *ast.IncDecStmt:
			if id, ok := ast.Unparen(n.X).(*ast.Ident); ok {
				t.steppedVars[t.info.ObjectOf(id)] = true
			}
		case *ast.ValueSpec:
			for i, id := range n.Names {
				if len(n.Names) == len(n.Values) {
					add(id, n.Values[i])
				} else if len(n.Values) > 0 {
					add(id, nil)
				} else {
					t.zeroVars[t.info.Defs[id]] = true
				}
			}
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{n.Key, n.Value} {
				if l != nil {
					add(l, nil)
				}
			}
		case *ast.FuncLit:
			params(n.Type.Params)
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				add(n.X, nil) // other code can write it
			}
		}
		return true
	})
	return out
}

// each tells if the variable id has a value in src, and is holds for each one.
func (t *translator) each(id *ast.Ident, src map[types.Object][]ast.Expr, seen map[types.Object]bool, is func(ast.Expr) bool) bool {
	o := t.info.Uses[id]
	if o == nil || len(src[o]) == 0 {
		return false
	}
	if seen[o] {
		return true // the assignment that is on the way answers for it
	}
	seen[o] = true
	return !slices.ContainsFunc(src[o], func(r ast.Expr) bool { return r == nil || !is(r) })
}

// fromPointer tells if the number e comes from a pointer that the function has.
func (t *translator) fromPointer(e ast.Expr, src map[types.Object][]ast.Expr, seen map[types.Object]bool) bool {
	is := func(e ast.Expr) bool { return t.fromPointer(e, src, seen) }
	switch x := ast.Unparen(e).(type) {
	case *ast.BinaryExpr:
		return is(x.X) || x.Op == token.ADD && is(x.Y)
	case *ast.CallExpr:
		if t.info.Types[x.Fun].IsType() && len(x.Args) == 1 {
			return isUnsafePointer(t.typeOf(x.Args[0])) || is(x.Args[0])
		}
		fn := t.callee(x)
		return fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "reflect" && slices.Contains([]string{"Pointer", "UnsafeAddr"}, fn.Name())
	case *ast.Ident:
		return t.each(x, src, seen, is)
	}
	return false
}

// hasPointers tells if a value of type ty has a pointer in its own memory: a string and a
// slice do.
func hasPointers(ty types.Type) bool {
	if isTypeParam(ty) {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer || u.Info()&types.IsString != 0
	case *types.Array:
		return u.Len() != 0 && hasPointers(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			if hasPointers(u.Field(i).Type()) {
				return true
			}
		}
		return false
	}
	return true
}
