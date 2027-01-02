package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// What a //lean:trusted body does to the memory of its parameters
// (issue #892).
//
// go2lean does not translate the body of a //lean:trusted function, so no
// rule of the translator rejects the Go code in it that the analyses do not
// follow: a write in a call of a function literal, through reflect, in a
// clear, through a pointer in a slice. findInOut looks for writes and
// misses these, and the model then said that the argument is the same after the
// call. So for a trusted body the question is the other way around: a
// parameter is written unless each use of it is one that is known only to
// read (paramUses). Else the function gives its final value back, as each
// function that writes a parameter does (findInOut), and only its contract
// says what the value is.
//
// The functions that a trusted body calls may have no translation either,
// so paramUses reads the body of each function of the program in this way.

// memUse is what a function can do with the memory of a parameter.
type memUse uint32

const (
	usedWrite  memUse = 1 << iota // it can write it
	usedResult                    // a result can share it
	// usedHidden: a result can share it in an opaque value (hides): an error, a
	// function or an interface of the standard library.
	usedHidden
	// usedKeep: it can put it in a place that lives after the call, or go2lean
	// does not know where it goes (issue #911, trustedkeep.go). It comes with
	// usedWrite.
	usedKeep
	usedLater   // it can write it after it returns, in a goroutine (issue #906)
	usedCalls   // the library can call a method of it (libraryCalls)
	usedDynamic // as dynamicUse says, if each value in an interface of the package has a type of the package
	usedGiven   // it gives it to a function that it gets in a parameter: the caller knows what that does
	usedAppend  // it can append to the slice: a write past its end, which a longer slice of the caller sees
	// The same as usedWrite (and usedKeep) and usedResult, for memory that the function gets
	// in a value that the caller cannot follow either (opaque). The
	// translated code has a model of these values with no memory, but another
	// trusted body can put a slice in one.
	opaqueWrite
	opaqueResult
	// usedRetyped: unsafe, or a function with no body, can give the memory another
	// type where usedResult or usedKeep puts it. It is not in opaqueUse, so it stays
	// for memory in an opaque value.
	usedRetyped
	// usedText: a result can have the memory as a string (trustedtext.go), and
	// usedTextKeep: another place that lives after the call can.
	usedText
	usedTextKeep
	// usedAway: it can put it in a place that go2lean does not follow (lost). It comes
	// with usedLost, which unsafe.Slice(&b[0], n) gives too.
	usedAway
	// usedOffset: it reads or writes a number at an offset in the memory of a slice of
	// numbers that the parameter is, or has in it. An argument with another slice there,
	// such as one of an array next to a pointer, can have an address there (offsetUse).
	usedOffset
	// usedHeld: something can read it after the function returns: a function literal or
	// a go statement that uses it, or a value of the library that has it (libraryHolds).
	// That matters for the memory of a pool (findPools).
	usedHeld
	// usedCap: it slices a slice of the parameter to a bound that is not visibly at most its
	// length. That shows the capacity, also if nothing reads the elements (issue #1076).
	usedCap
	// usedCapIf: the same, for a bound that a //lean:requires of the function gives. It is
	// usedCap in a body that calls the function, as nothing proves the condition there.
	usedCapIf
	// usedPast: the parameter has a pointer in it, and it can read with unsafe outside of the
	// value that the pointer points to (pastValue). For the address of a field, that can be the
	// header of a slice or an address in the same struct (issue #1674).
	usedPast
	// usedHook: the library can give it to a method of the program with a name of libraryHooks.
	// A package that calls the function can have such methods that this one does not see.
	usedHook
)

// usedLost is a use that go2lean does not follow.
const usedLost = usedWrite | usedKeep

// methodUse is what a method that a call finds in an interface can do with the memory,
// except what the results of the call show.
const methodUse = usedLost | usedLater | usedRetyped | usedAway | textLost | usedHeld

// opaqueUse gives use for memory in an opaque value.
func opaqueUse(use memUse) memUse {
	out := use &^ (usedWrite | usedKeep | usedLater | usedResult | usedHidden | usedAppend)
	if use&usedWrite != 0 {
		out |= opaqueWrite
	}
	if use&(usedResult|usedHidden) != 0 {
		out |= opaqueResult
	}
	return out
}

// flowState is what use knows of the value of an expression.
type flowState struct {
	shared bool // the place is in the memory, and not only in the variable
	direct bool // the value is a part of the parameter, with the type that it has there
	opaque bool // the memory comes from an opaque part of the parameter
	whole  bool // the memory can be the memory of the parameter itself, and not of an element or a field
	// results tells which results of a call that gives more than one can have the
	// memory (resultBits), or is 0 if each one can.
	results uint64
	// from is the type of the memory if the value is an unsafe.Pointer or a uintptr
	// that a pointer to it gave, and other tells that the value has another type for
	// the memory: (*byte)(unsafe.Pointer(&s.n)).
	from  types.Type
	other bool
	// elem: the value is the address of an element of a slice, so a slice that
	// unsafe.Slice makes from it has the elements of that slice. Else it can have a
	// field or a variable as its element, which no slice has without unsafe: that is
	// other too. It is false for what the value points to, for a part of it, and for
	// what a call gives.
	elem bool
	// numbers: elem, and that slice is the parameter, a part of it or a slice in it, and
	// has no memory in its elements (isNumbers). Else a number that the body reads near there can be
	// an address (issue #1217).
	numbers bool
}

// convert gives the state of a value of type from after a conversion to the
// type to.
func (st flowState) convert(from, to types.Type) flowState {
	p, isPtr := from.Underlying().(*types.Pointer)
	q, toPtr := to.Underlying().(*types.Pointer)
	switch {
	case isPtr && isUnsafePointer(to):
		st.from = p.Elem()
	case toPtr && isUnsafePointer(from):
		st.other = st.other || st.from != nil && !types.Identical(st.from, q.Elem())
		st.from = nil
	case isPtr && toPtr: // from *S to *T, for two structs with the same fields
		st.other = st.other || !types.Identical(p.Elem(), q.Elem())
	}
	return st
}

// result gives the state for the result of the call c, which can have the memory. An
// address that reflect gives says nothing of the type of the memory.
func (st flowState) result(t *translator, c *ast.CallExpr) flowState {
	if st.from == nil && givesAddress(t.typeOf(c)) {
		st.from = types.Typ[types.Invalid] // no pointer has this type
	}
	return st
}

// retyped adds usedRetyped to the use of a value with the state st, if the use
// puts the value in a place that lives after the call.
func (st flowState) retyped(use memUse) memUse {
	if (st.other || st.from != nil) && use&(usedResult|usedHidden|usedKeep) != 0 {
		use |= usedRetyped
	}
	return use
}

// flowTo is called for each local variable that takes a value.
type flowTo func(v *types.Var, st flowState)

// bodyFlow follows the values in the body of a function.
type bodyFlow struct {
	t          *translator
	fd         *ast.FuncDecl
	parent     map[ast.Node]ast.Node
	uses       map[*types.Var][]*ast.Ident
	syncCopies uint8               // of copiesSync: 0 is not known, 1 no, 2 yes
	ownCalls   map[*types.Var]bool // see fromOwnCalls
	otherCode  bool                // the body is of another module (otherwait.go)
	// results are the named results, which a return with no value gives.
	results map[*types.Var]bool
	// litResults are those of the function literals.
	litResults map[*types.Var]bool
	late       []lateCode           // the code that can run after the function returns
	waited     []ast.Node           // the start of each goroutine that the body waits for
	fresh      map[*types.Var]uint8 // see isFresh
	escapes    map[*ast.FuncLit]int // see litRuns
	varRuns    map[*types.Var]int   // see litRuns
	settledAt  int                  // len(late) when settle computed them
	asReader   bool                 // a bytes.Reader has the memory of its slice (readerUse)
	readers    uint8                // see reachesReader
	lateNames  uint8                // see namesLate
	hooks      map[ast.Expr]bool    // the values that hook adds
	// given are the parameters with a function of the translated code, which writes nothing
	// (bodyWrites), and follows the variables that gives looks at.
	given   []*types.Var
	follows map[*types.Var]bool
	// followed is the parameter that param follows, or nil.
	followed *types.Var
	// pass is the last pass of findParamUses that ran the body, and asked are
	// the functions whose uses it asked for.
	pass      int
	asked     map[*types.Func]bool
	givesLate uint8                       // of canRunLate: 1 if not, 2 if it can
	sources   map[types.Object][]ast.Expr // valueSources, for readsHeader
	past      *pastReads                  // of findPast, or nil before it ran
	// recovered: the body recovered the memory, so a panic gives it only to code that
	// recovers it as the body did (writesRecovered).
	recovered  bool
	followText bool // text follows an argument into the functions of the package (textParam)
	// onCall gets each call that memory finds with the memory in the argument e.
	onCall func(c *ast.CallExpr, e ast.Expr)
}

func (t *translator) newBodyFlow(fd *ast.FuncDecl) *bodyFlow {
	b := &bodyFlow{t: t, fd: fd, parent: map[ast.Node]ast.Node{}, uses: map[*types.Var][]*ast.Ident{}, results: map[*types.Var]bool{}, litResults: map[*types.Var]bool{}, asked: map[*types.Func]bool{}}
	var stack []ast.Node
	ast.Inspect(fd, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if len(stack) > 0 {
			b.parent[n] = stack[len(stack)-1]
		}
		stack = append(stack, n)
		if id, ok := n.(*ast.Ident); ok {
			if v, ok := t.info.Uses[id].(*types.Var); ok {
				b.uses[v] = append(b.uses[v], id)
			}
		}
		if lit, ok := n.(*ast.FuncLit); ok {
			for v := range t.typeOf(lit).(*types.Signature).Results().Variables() {
				b.litResults[v] = true
			}
		}
		return true
	})
	res := t.funcObj(fd).Type().(*types.Signature).Results()
	for i := 0; i < res.Len(); i++ {
		b.results[res.At(i)] = true
	}
	b.fresh, b.follows = map[*types.Var]uint8{}, map[*types.Var]bool{}
	b.findLate()
	return b
}

// findParamUses computes paramUses: for each function of the package and
// each parameter (the receiver is 0), what it can do with its memory. It is
// a fixed point over the calls, from no use.
func (t *translator) findParamUses() {
	t.paramUses, t.allUses = map[*types.Func][]memUse{}, nil
	var flows []*bodyFlow
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		ps := allParams(fn.Type().(*types.Signature))
		uses := make([]memUse, len(ps))
		if fd.Body != nil {
			flows = append(flows, t.newBodyFlow(fd))
		} else {
			for i, p := range ps {
				uses[i] = t.paramUse(fn, i) // not known: fn has no uses yet
				if t.noEscape(fd, p) {
					uses[i] = usedWrite
				}
			}
		}
		t.paramUses[fn] = uses
	})
	// changed has, for each function, the pass that changed its uses last.
	changed, pass := map[*types.Func]int{}, 0
	for last := 0; last == pass; {
		pass++
		for _, b := range flows {
			fn := t.funcObj(b.fd)
			if b.pass > 0 {
				// The body gives the same uses again if it asked for none that
				// changed after it ran.
				again := false
				for g := range b.asked {
					again = again || changed[g] >= b.pass
				}
				if !again {
					continue
				}
			}
			b.pass = pass
			t.bodyRuns++
			t.asked = b.asked
			for i, p := range allParams(fn.Type().(*types.Signature)) {
				// param can give less for more uses of the calls (a value that is
				// lost is in no result), so a use stays: else this may not end.
				if use := t.paramUses[fn][i] | b.param(p) | b.readerUse(p); use != t.paramUses[fn][i] {
					t.paramUses[fn][i] = use
					// nil is each method (methodUses).
					changed[fn], changed[nil], last = pass, pass, pass
					t.allUses = nil
				}
			}
			t.asked = nil
		}
	}
}

// hasTrusted tells if the package has a function with //lean:trusted.
func (t *translator) hasTrusted() (found bool) {
	t.eachFunc(func(fd *ast.FuncDecl, _ *types.Func) {
		found = found || docHas(fd.Doc, "//lean:trusted")
	})
	return found
}

// trustedUses tells if the bodies of //lean:trusted functions use fn, a function
// with no body such as one in assembly, and no other code that a contract
// reaches does. They are not translated, and a call of fn there counts as one
// that go2lean cannot follow: it writes its arguments and reads inputs (paramUse,
// findStateUses). It can keep an argument too, if it has no //go:noescape line
// (noEscape). Other functions that use fn are left out, but not one that runs
// before the functions of the package do (runsFirst): initVars would lose what
// it writes. The same can happen in a package that imports this one, which the
// error does not reach, so there no function is left out.
func (t *translator) trustedUses(fn types.Object) bool {
	uses := 0
	for _, o := range t.usesInCode() {
		if o == fn {
			uses++
		}
	}
	trusted, seen := 0, 0
	others := map[types.Object]*ast.Ident{}
	t.eachFunc(func(fd *ast.FuncDecl, user *types.Func) {
		if fd.Body == nil {
			return
		}
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && t.info.Uses[id] == fn {
				switch {
				case docHas(fd.Doc, "//lean:trusted"):
					trusted, seen = trusted+1, seen+1
				case t.scope.skippable(user):
					others[user], seen = id, seen+1
				}
			}
			return true
		})
	})
	if trusted == 0 || seen != uses {
		return false
	}
	if len(others) == 0 {
		return true
	}
	if t.opts.Imported {
		return false
	}
	first := t.runsFirst()
	for user := range others {
		if first[user] {
			return false
		}
	}
	for user, id := range others {
		t.drop(user, t.fset.Position(id.Pos()), "it uses "+id.Name+", which has no body")
	}
	return true
}

// runsFirst gives the init functions, and the declarations that they and the
// initial values of the package-level variables name (namedFrom).
func (t *translator) runsFirst() map[types.Object]bool {
	return t.namedFrom(isInit)
}

// isInit tells if Go runs code of the declaration d before main.
func isInit(d scopeDecl) bool {
	switch n := d.node.(type) {
	case *ast.FuncDecl:
		return n.Recv == nil && n.Name.Name == "init"
	case *ast.ValueSpec:
		return len(n.Values) > 0
	}
	return false
}

// namedFrom gives the declarations for which is is true, and those that they name,
// directly or through other declarations. A type that they name counts with all its
// methods, because an interface or a function of another package can call them.
func (t *translator) namedFrom(is func(scopeDecl) bool) map[types.Object]bool {
	nodes, methods := map[types.Object]ast.Node{}, map[string][]types.Object{}
	named := map[types.Object]bool{}
	var walk func(n ast.Node)
	mark := func(obj types.Object) {
		if n := nodes[obj]; n != nil && !named[obj] {
			named[obj] = true
			walk(n)
		}
	}
	walk = func(n ast.Node) {
		ast.Inspect(n, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				switch o := t.info.Uses[id].(type) {
				case *types.Func:
					mark(o.Origin())
				case *types.Var:
					mark(o)
				case *types.TypeName:
					if nodes[o] != nil && !named[o] {
						mark(o)
						for _, m := range methods[o.Name()] {
							mark(m)
						}
					}
				}
			}
			return true
		})
	}
	var roots []types.Object
	for _, d := range t.scope.decls {
		nodes[d.obj] = d.node
		if fd, ok := d.node.(*ast.FuncDecl); ok && fd.Recv != nil {
			methods[recvTypeName(d.obj)] = append(methods[recvTypeName(d.obj)], d.obj)
		}
		if is(d) {
			roots = append(roots, d.obj)
		}
	}
	for _, r := range roots {
		mark(r)
	}
	return named
}

// checkTrustedWrites rejects a trusted function that can write memory in a
// parameter that is not a slice, a map or a pointer: the function gives back
// only the final value of one of those.
func (f *funcCtx) checkTrustedWrites() {
	t := f.t
	fn := t.funcObj(f.fd)
	for i, p := range allParams(f.sig) {
		use := t.paramUses[fn][i]
		if use&usedLater != 0 {
			what := "the //lean:trusted function " + f.fd.Name.Name + " can write the memory of its parameter " + p.Name() + " after it returns, in a goroutine or through a value that the standard library keeps"
			t.unsupportedFix(f.fd, what,
				what+": the model of a call has no effect after its return (issue #906)",
				"Wait for the goroutine: go2lean sees it for a local sync.WaitGroup w, with w.Add(1) before the go statement, defer w.Done() first in the goroutine, and w.Wait() as a statement of the function body.")
			return
		}
		if where := t.carries(f.sig, p, use); where != "" {
			what := "the //lean:trusted function " + f.fd.Name.Name + " can put the memory of its parameter " + p.Name() + " in " + where
			t.unsupportedFix(f.fd, what,
				what+": the model of an error, a function or an interface of the standard library has no memory, so it does not see that another function writes the parameter through it (issue #909)",
				"Copy the parameter in the code that calls the function, or do not give this value back.")
			return
		}
		inout := slices.Contains(t.inout[fn], i)
		if inout {
			if where := t.keepsShared(f.sig, p); where != "" && use&usedKeep != 0 {
				what := "the //lean:trusted function " + f.fd.Name.Name + " can keep the memory of its parameter " + p.Name() + " in " + where
				fix := ""
				if t.callsAsm(f.fd) && !docHas(f.fd.Doc, "//lean:same_pointers") {
					fix = " If assembly gets it, and leaves each slice and pointer where it is, say so with //lean:same_pointers (see contracts.md)."
				}
				t.unsupportedFix(f.fd, what,
					what+": the model does not know that the two share memory, so a later write to one would not change the other (issue #911)",
					"Store the value, or a copy of it, in code that go2lean translates. If the body does not keep the parameter, use it without a function literal that escapes, reflect or unsafe."+fix)
				return
			}
		}
		if _, ok := p.Type().Underlying().(*types.Slice); ok && use&usedAppend != 0 {
			what := "the //lean:trusted function " + f.fd.Name.Name + " can append to its parameter " + p.Name()
			t.unsupportedFix(f.fd, what,
				what+", or use memory after its length: that is memory that a longer slice of the caller has, and that the model of the function does not have (issues #892 and #1516)",
				"Append to a copy (append([]T(nil), "+p.Name()+"...)), or give the function a pointer to the slice. For a part of the slice, say that it ends at the length: "+p.Name()+"[:n:len("+p.Name()+")], which panics if n is more.")
			return
		}
		if where := t.retypedIn(fn, use); where != "" {
			what := "the //lean:trusted function " + f.fd.Name.Name + " can put the memory of its parameter " + p.Name() + ", with another type, in " + where
			t.unsupportedFix(f.fd, what,
				what+": the model does not see that a later write to one changes the other, since values of two types share no memory without unsafe",
				"Give a copy, or give the numbers that the caller needs.")
			return
		}
		if inout || use&usedWrite == 0 {
			continue
		}
		what := "the //lean:trusted function " + f.fd.Name.Name + " can write the memory in its parameter " + p.Name() + " of type " + types.TypeString(p.Type(), t.qualifier)
		t.unsupportedFix(f.fd, what,
			what+": go2lean does not know that each use of the parameter in the body only reads it, and the model gives back the final value only of a slice, a map or a pointer (issue #892)",
			"Give the function the slice, the map or a pointer, or the parts that it needs (numbers and strings).")
		return
	}
}

// retypedIn tells where the function fn can put memory of a
// parameter with another type (usedRetyped, usedText): "its result", or a parameter
// that has a place for it. It is "" if there is no such place.
func (t *translator) retypedIn(fn *types.Func, use memUse) string {
	sig := fn.Type().(*types.Signature)
	if use&usedRetyped != 0 && holdsNode(sig.Results()) {
		return "a //lean:heap node in its result"
	}
	if use&usedRetyped != 0 && !opaque(sig.Results()) || use&usedText != 0 && holdsText(sig.Results()) {
		return "its result"
	}
	for _, q := range allParams(sig) {
		if use&usedTextKeep != 0 && textPlace(q.Type(), false) && textPlace(q.Type(), t.onlyAsked(fn, q, map[*types.Var]bool{})) {
			return "its parameter " + q.Name()
		}
		if use&usedRetyped == 0 || use&(usedKeep|usedTextKeep) == 0 {
			continue
		}
		var elem types.Type
		switch u := q.Type().Underlying().(type) {
		case *types.Slice:
			elem = u.Elem()
		case *types.Map:
			elem = u.Elem()
		case *types.Pointer:
			elem = u.Elem()
		default:
			continue
		}
		if !opaque(elem) || holdsNode(elem) {
			return "its parameter " + q.Name()
		}
	}
	return ""
}

// carries tells where a function with the signature sig and the use use of its
// parameter p can give the memory of p back in a value whose model has no
// memory: "its result", or another parameter that it can write. It is "" if
// there is no such place. With usedHidden go2lean saw the memory go to such a
// result. Else it does not know each way of the memory, so each use other than
// a plain read can put it there. An error is such a place if it can hold the
// memory (errorHolds). But if go2lean knows where the memory went (no usedKeep),
// and the program has no such error of its own (errorsMade), it is not.
func (t *translator) carries(sig *types.Signature, p *types.Var, use memUse) string {
	if use&usedHidden != 0 {
		return "its result"
	}
	if use&(usedLost|usedResult) == 0 && (use&usedCalls == 0 || opaque(p.Type())) {
		return ""
	}
	hides := func(ty types.Type) bool {
		return hiding(ty, func() bool {
			return t.errorHolds(p.Type()) && (use&usedKeep != 0 || t.holdsError(p.Type()) || t.errorsMade())
		})
	}
	for i := 0; i < sig.Results().Len(); i++ {
		if hides(sig.Results().At(i).Type()) {
			return "its result"
		}
	}
	for _, q := range allParams(sig) {
		switch q.Type().Underlying().(type) {
		case *types.Slice, *types.Map, *types.Pointer:
			if q != p && holdsVisible(q.Type()) && hides(q.Type()) {
				return "its parameter " + q.Name()
			}
		}
	}
	return ""
}

// hiding tells if a value of type ty can have an opaque value that holds
// memory: a function, an interface of the standard library, or an error if errs
// gives true.
func hiding(ty types.Type, errs func() bool) (found bool) {
	typesIn(ty, func(ty types.Type) {
		switch _, isFunc := ty.Underlying().(*types.Signature); {
		case isError(ty):
			found = found || errs()
		case isFunc, types.IsInterface(ty) && opaque(ty):
			found = true
		}
	})
	return found
}

// holdsKind tells if a result of type ty can have the memory that the uses kinds
// (usedResult, usedHidden) say.
func holdsKind(ty types.Type, kinds memUse) bool {
	return kinds&usedResult != 0 && !opaque(ty) || kinds&usedHidden != 0 && hiding(ty, func() bool { return true })
}

// resultBits gives a bit for each result of the call c, which gives more than one, that
// can have the memory that kinds says. The types that count are those of the results, and
// not those of the places that take them: an error can go to an any. For a generic function,
// kinds comes from its body, where a result has the type T, and for the call T can be an
// error (issue #2013).
func (t *translator) resultBits(c *ast.CallExpr, kinds memUse) (bits uint64) {
	ty, decl := t.typeOf(c), t.typeOf(c)
	if fn := t.callee(c); fn != nil && fn.Pkg() != nil {
		decl = fn.Origin().Signature().Results()
	}
	for i := range resultCount(ty) {
		if holdsKind(resultType(ty, i), kinds) || holdsKind(resultType(decl, i), kinds) {
			bits |= resultBit(i)
		}
	}
	return bits
}

func resultBit(i int) uint64 { return 1 << min(i, 63) }

// resultKinds gives usedResult and usedHidden for a value of type ty.
func resultKinds(ty types.Type) (kinds memUse) {
	if !opaque(ty) {
		kinds |= usedResult
	}
	if hiding(ty, func() bool { return true }) {
		kinds |= usedHidden
	}
	return kinds
}

// errorHolds tells if an error can hold memory of a value of the type param:
// the program has a type of an error with memory in it, or the value can
// have an error or a pointer that is one.
func (t *translator) errorHolds(param types.Type) bool {
	if t.holdsError(param) {
		return true
	}
	return t.declaresMemError() || t.stdErrorHolds(param)
}

// stdErrorHolds tells if an error type of a package of the standard library
// that the program imports has a place for memory of a value of the type param
// (exec.ExitError.Stderr). The interfaces in these types (net.OpError.Addr) hold
// values of the library.
func (t *translator) stdErrorHolds(param types.Type) bool {
	src := t.memPlaces(param)
	for _, p := range append(t.programImports(), t.pkg) {
		for _, q := range t.directImports(p) {
			if !isStdPath(q.Path()) {
				continue
			}
			for _, n := range q.Scope().Names() {
				tn, ok := q.Scope().Lookup(n).(*types.TypeName)
				if !ok || !tn.Exported() || types.IsInterface(tn.Type()) || !t.isErrorType(tn.Type()) {
					continue
				}
				if n, ok := tn.Type().(*types.Named); ok && n.TypeParams().Len() > 0 {
					continue
				}
				places := t.memPlaces(types.NewPointer(tn.Type()))
				places.slots = slices.DeleteFunc(places.slots, func(s memSlot) bool { return types.IsInterface(s.ty) })
				if places.takes(src) {
					return true
				}
			}
		}
	}
	return false
}

// isErrorType tells if ty or a pointer to it is an error.
func (t *translator) isErrorType(ty types.Type) bool {
	m, _, _ := types.LookupFieldOrMethod(types.NewPointer(ty), true, t.pkg, "Error")
	return m != nil
}

// holdsError tells if a value of type ty can be an error with memory in it, or
// has one: an interface, a type parameter or an error type.
func (t *translator) holdsError(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		found = found || isTypeParam(ty) || types.IsInterface(ty) && !opaque(ty) || !types.IsInterface(ty) && t.isErrorType(ty)
	})
	return found
}

// paramUse gives what the function fn does with the memory of its argument
// j (the receiver is 0).
func (t *translator) paramUse(fn *types.Func, j int) memUse {
	fn = fn.Origin()
	sig := fn.Type().(*types.Signature)
	if n := len(allParams(sig)); sig.Variadic() && j >= n {
		j = n - 1
	}
	if t.asked != nil {
		t.asked[fn] = true
	}
	uses := t.paramUses[fn]
	if t.isDep(fn.Pkg()) {
		t.depInOut(fn) // analyses the package
		if s := t.opts.depSum[fn.Pkg().Path()][funcKey(fn)]; s != nil {
			uses = s.uses
		}
	}
	if j >= len(uses) {
		return noBodyUse(sig)
	}
	return uses[j]
}

// noBodyUse gives the use of a parameter of a function with no body and the
// signature sig: it is not known, and a result can have the memory with another
// type, or as a string.
func noBodyUse(sig *types.Signature) memUse {
	use := usedLost
	if !opaque(sig.Results()) {
		use |= usedRetyped
	}
	typesIn(sig.Results(), func(ty types.Type) {
		if isString(ty) {
			use |= usedText
		}
	})
	return use
}

// param gives what the body does with the memory of the parameter p: with p,
// and with each local variable that can take a value from its memory.
func (b *bodyFlow) param(p *types.Var) (use memUse) {
	if holdsText(p.Type()) {
		use |= b.dataUse()
	}
	if !holdsVisible(p.Type()) {
		return use
	}
	if b.pastValue(p) {
		use |= usedPast
	}
	b.followed = p
	for _, id := range b.uses[p] {
		use |= b.memory(id, flowState{direct: true, whole: true})
	}
	b.followed = nil
	if use&usedRetyped != 0 && use&usedKeep != 0 && b.setsText() {
		use |= textLost
	}
	return use
}

// memory gives what the body does with the memory of e, a use of a parameter
// or another expression: with e, and with each local variable that can take
// a value from it.
func (b *bodyFlow) memory(e ast.Expr, st flowState) (use memUse) {
	type local struct {
		v  *types.Var
		st flowState
	}
	seen := map[local]bool{}
	var todo []local
	flow := func(v *types.Var, st flowState) {
		st.shared = false
		if l := (local{v, st}); !seen[l] {
			seen[l] = true
			todo = append(todo, l)
		}
	}
	use = b.at(e, b.use(e, st, flow))
	for len(todo) > 0 {
		l := todo[0]
		todo = todo[1:]
		if b.results[l.v] {
			if l.st.opaque {
				use |= opaqueResult
			} else {
				use |= l.st.retyped(resultKinds(l.v.Type()))
			}
		}
		if b.litResults[l.v] {
			use |= b.lost() // the caller of the function literal gets it
		}
		for _, id := range b.uses[l.v] {
			use |= b.at(id, b.use(id, l.st, flow))
		}
	}
	return use
}

// holdsNode tells if a value of type ty can reach a //lean:heap node, or has one in it: for
// a *struct{ p P }, &x.p is a node.
func holdsNode(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || isHeapPtr(ty) || heapNamed(ty) != nil })
	return found
}

// holdsVisible tells if a value of type ty can hold memory that a caller
// sees: a slice, a map or a pointer, also as an integer (uintptr) or in a
// struct, an array or an interface. An address of the heap is not
// one (the heap has the memory: trustedstate.go), and neither is a value of the
// standard library that nothing writes.
func holdsVisible(ty types.Type) bool { return holdsMemoryIn(ty, true) }

// opaque tells if the memory in a value of type ty is only in an error or an
// interface of the standard library. The model of such a value
// has no memory, so the translated code sees no change of it.
func opaque(ty types.Type) bool { return !holdsMemoryIn(ty, false) }

func isIterator(ty types.Type) bool {
	_, ok := ty.Underlying().(*types.Signature)
	return ok
}

func holdsMemoryIn(ty types.Type, inOpaque bool) bool {
	seen := map[types.Type]bool{}
	var holds func(ty types.Type) bool
	holds = func(ty types.Type) bool {
		if ty == nil {
			return true
		}
		ty = types.Unalias(ty)
		if seen[ty] || isHeapPtr(ty) || neverWritten(ty) {
			return false
		}
		seen[ty] = true
		if isTypeParam(ty) {
			return true
		}
		switch u := ty.Underlying().(type) {
		case *types.Basic:
			return u.Kind() == types.UnsafePointer || u.Kind() == types.Uintptr
		case *types.Signature:
			return false // see callUse and method: what makes a function with the memory is a write
		case *types.Interface:
			n, ok := ty.(*types.Named)
			return inOpaque || !isError(ty) && (!ok || n.Obj().Pkg() == nil || !isStdPath(n.Obj().Pkg().Path()))
		case *types.Array:
			return holds(u.Elem())
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				if holds(u.Field(i).Type()) {
					return true
				}
			}
			return false
		case *types.Tuple:
			for i := 0; i < u.Len(); i++ {
				if holds(u.At(i).Type()) {
					return true
				}
			}
			return false
		}
		return true
	}
	return holds(ty)
}

// neverWritten: a type of the standard library with pointers whose methods
// write nothing that a program sees.
func neverWritten(ty types.Type) bool {
	if _, ok := ty.(*types.Pointer); ok {
		return isStdPointer(ty, "os.File", "log.Logger")
	}
	n, ok := ty.(*types.Named)
	return ok && n.Obj().Pkg() != nil && slices.Contains([]string{"time.Time", "net/netip.Addr", "net/netip.AddrPort", "net/netip.Prefix"}, n.Obj().Pkg().Path()+"."+n.Obj().Name())
}

// isFixed: a pointer to a type of the standard library that gives the same
// results at each call, until code writes it: re.UnmarshalText(b) (issue #1297).
func isFixed(ty types.Type) bool {
	return isStdPointer(ty, "regexp.Regexp", "strings.Replacer", "time.Location")
}

// isStdPointer tells if ty is a pointer to one of the types names of the
// standard library.
func isStdPointer(ty types.Type, names ...string) bool {
	p, ok := ty.(*types.Pointer)
	if !ok {
		return false
	}
	n, ok := types.Unalias(p.Elem()).(*types.Named)
	return ok && n.Obj().Pkg() != nil && slices.Contains(names, n.Obj().Pkg().Path()+"."+n.Obj().Name())
}

// use gives what the code does with the memory of the value of e, a use of a
// variable: it goes from e to the expressions around it as long as they can
// hold the memory. It calls flow for each local variable that takes such a
// value. A use that it does not know is a write.
func (b *bodyFlow) use(e ast.Expr, st flowState, flow flowTo) (use memUse) {
	t := b.t
	id := e
	// before is the use of the memory outside of an opaque value.
	var before memUse
	toOpaque := func() {
		if !st.opaque {
			before, use, st.opaque = use, 0, true
		}
	}
	// lost is the use of the memory by unsafe.Slice, unsafe.SliceData and unsafe.Add.
	var lost memUse
	defer func() {
		use = st.retyped(use)
		if st.opaque {
			use = before | opaqueUse(use)
		}
		use |= lost
	}()
	for {
		if b.hooks[e] {
			return use | usedWrite | usedLater // the library can call a method of it later
		}
		up := b.parent[e]
		// The place itself: a part of it, its address, or a write of it.
		switch p := up.(type) {
		case *ast.ParenExpr:
			e = p
			continue
		case *ast.SelectorExpr:
			s := t.info.Selections[p]
			if s == nil {
				return use | b.lost()
			}
			if s.Kind() != types.FieldVal {
				if _, ok := t.typeOf(e).Underlying().(*types.Interface); ok && st.direct && opaque(t.typeOf(e)) {
					toOpaque()
				}
				return use | b.method(p, e, st, flow)
			}
			if t.isHeapPtrExpr(e) {
				return use // a node of the heap: trustedstate.go
			}
			st.shared, st.elem = st.shared || s.Indirect(), false
			e = p
			continue
		case *ast.IndexExpr:
			if p.X != e {
				if holdsVisible(t.typeOf(e)) {
					return use | b.lost() // a key, which m[k] = v keeps
				}
				return use
			}
			if _, isArray := t.typeOf(e).Underlying().(*types.Array); !isArray {
				st.shared = true
			}
			st.whole, st.elem = st.whole && !st.direct, false
			e = p
			continue
		case *ast.StarExpr:
			if t.isHeapPtrExpr(e) {
				return use
			}
			st.shared, st.elem = true, false
			e = p
			continue
		case *ast.SliceExpr:
			if p.X != e {
				return use
			}
			if b.pastLen(p) {
				if b.requiresLen(p.X, p.High) {
					use |= usedCapIf
				} else {
					use |= usedCap
				}
				if st.whole && !b.lenOf(p) {
					use |= usedWrite | usedAppend // the memory after the end
				}
			}
			if p.Slice3 && b.atMostLen(p.X, p.Max) {
				st.whole = false // it has no memory after the end
			}
			st.shared = true
			e = p
			continue
		case *ast.UnaryExpr:
			if p.Op == token.AND {
				ix, ok := ast.Unparen(p.X).(*ast.IndexExpr)
				st.elem = ok && isSliceType(t.typeOf(ix.X))
				st.numbers = ok && b.isNumbers(ix.X, st)
				st.shared = true
				e = p
				continue
			}
		case *ast.IncDecStmt:
			if st.shared {
				return use | usedWrite
			}
			return use
		case *ast.AssignStmt:
			if slices.Contains(p.Lhs, e) {
				if st.shared {
					return use | usedWrite
				}
				return use
			}
		case *ast.RangeStmt:
			if p.X != e {
				if st.shared {
					return use | usedWrite
				}
				return use
			}
		}
		// The value of e.
		if st.other && !holdsVisible(t.typeOf(e)) {
			return use | b.text(e) // *(*string)(unsafe.Pointer(&b))
		}
		if r, ok := up.(*ast.RangeStmt); !holdsVisible(t.typeOf(e)) && !(ok && r.X == e && isIterator(t.typeOf(e))) {
			return use
		}
		if st.direct && opaque(t.typeOf(e)) {
			toOpaque()
		}
		switch p := up.(type) {
		case *ast.AssignStmt:
			if p.Tok == token.ASSIGN && b.movesBack(p, id) {
				return use
			}
			i := slices.Index(p.Rhs, e)
			st.direct = st.direct && types.Identical(t.typeOf(p.Lhs[i]), t.typeOf(e))
			return use | b.into(p.Lhs, i, len(p.Rhs), st, flow)
		case *ast.ValueSpec:
			var lhs []ast.Expr
			for _, id := range p.Names {
				lhs = append(lhs, id)
			}
			i := slices.Index(p.Values, e)
			st.direct = st.direct && types.Identical(t.typeOf(p.Names[i]), t.typeOf(e))
			return use | b.into(lhs, i, len(p.Values), st, flow)
		case *ast.KeyValueExpr:
			lit, ok := b.parent[p].(*ast.CompositeLit)
			if !ok {
				return use | b.lost()
			}
			e = lit
		case *ast.CompositeLit:
			e = p
		case *ast.TypeAssertExpr:
			if p.Type != nil {
				e = p
				st.direct = false
				continue
			}
			// switch x := e.(type): x has a variable for each case.
			as, ok := b.parent[p].(*ast.AssignStmt)
			if !ok {
				return use
			}
			sw, ok := b.parent[as].(*ast.TypeSwitchStmt)
			if !ok {
				return use | b.lost()
			}
			for _, cc := range sw.Body.List {
				if v, ok := t.info.Implicits[cc].(*types.Var); ok {
					flow(v, flowState{opaque: st.opaque, whole: st.whole, from: st.from, other: st.other, elem: st.elem})
				}
			}
			return use
		case *ast.CallExpr:
			if tv := t.info.Types[p.Fun]; tv.IsType() {
				st = st.convert(t.typeOf(e), tv.Type)
			}
			if t.isUnsafeCall(p, "String") {
				return use | usedLost | b.text(p)
			}
			if slices.Index(p.Args, e) == 0 && t.isUnsafeCall(p, "SliceData") && b.isNumbers(e, st) {
				st.elem, st.numbers = true, true // as &s[0]
				e = p
				break
			}
			if slices.Index(p.Args, e) == 0 && st.elem && st.numbers && t.isUnsafeCall(p, "Add") && b.usesNumber(p) {
				lost |= usedOffset
				e = p
				break
			}
			if slices.Index(p.Args, e) == 0 && (t.isUnsafeCall(p, "Slice") || t.isUnsafeCall(p, "SliceData") || t.isUnsafeCall(p, "Add")) {
				// The body can reach all the memory from here. What it does
				// with the result says only if another place has the memory
				// with another type.
				if lost |= usedLost; st.opaque {
					lost = opaqueUse(lost)
				}
				st.other = st.other || !st.elem && t.isUnsafeCall(p, "Slice")
				if t.isUnsafeCall(p, "SliceData") {
					st.elem, st.numbers = true, false
				}
				e = p
				break
			}
			u, result := b.arg(p, e, st, flow)
			use |= u
			if result == 0 || use&usedKeep != 0 {
				return use
			}
			if result&opaqueResult != 0 {
				toOpaque()
			}
			if resultCount(t.typeOf(p)) > 1 {
				st.results = t.resultBits(p, result)
			}
			if !t.info.Types[p.Fun].IsType() {
				st = st.result(t, p)
				st.elem = false
			}
			e = p
		case *ast.ReturnStmt:
			if b.inLit(p) {
				return use | b.lost() // the caller of the function literal gets it
			}
			// A deferred function literal can use a named result after this.
			res := t.funcObj(b.fd).Type().(*types.Signature).Results()
			to := flowState{opaque: st.opaque, whole: st.whole, from: st.from, other: st.other, elem: st.elem}
			if i := slices.Index(p.Results, e); len(p.Results) == res.Len() {
				flow(res.At(i), to)
				return use | resultKinds(res.At(i).Type())
			}
			for i := 0; i < res.Len(); i++ {
				if ty := res.At(i).Type(); st.results == 0 && holdsVisible(ty) || st.results&resultBit(i) != 0 {
					flow(res.At(i), to)
					use |= resultKinds(ty)
				}
			}
			return use
		case *ast.RangeStmt:
			switch t.typeOf(e).Underlying().(type) {
			case *types.Slice, *types.Array, *types.Map, *types.Pointer:
			case *types.Signature:
				// An iterator of the library over the memory (callUse): the
				// loop writes it, or the library gives a part of it.
				use |= usedWrite
			case *types.Chan:
			default:
				return use | b.lost()
			}
			for _, x := range []ast.Expr{p.Key, p.Value} {
				if x != nil && holdsVisible(t.typeOf(x)) {
					// x has the type of the element, or the assignment converts it.
					use |= b.into([]ast.Expr{x}, 0, 1, flowState{direct: st.direct && p.Tok == token.DEFINE, opaque: st.opaque, whole: st.whole && !st.direct, from: st.from, other: st.other}, flow)
				}
			}
			return use
		case *ast.BinaryExpr:
			e = p // a comparison, or arithmetic with a uintptr
		case *ast.UnaryExpr:
			if p.Op != token.ARROW {
				return use | b.lost()
			}
			e = p // a value that the function put in the channel
		case *ast.SendStmt:
			if p.Chan == e {
				return use | usedWrite
			}
			return use | b.sink(p.Chan, st, flow)
		case *ast.ExprStmt, *ast.CaseClause, *ast.SwitchStmt:
			return use
		default:
			return use | b.lost()
		}
		st.shared = true
		st.direct = false
	}
}

// inFollowed tells if e, with the state st, is the parameter that go2lean follows or a
// part of it, and not a slice of an array in it: a.x[:] has the fields after x next to it.
// So a slice in the value of e is one that the caller gave.
func (b *bodyFlow) inFollowed(e ast.Expr, st flowState) bool {
	if !st.direct || b.followed == nil || b.t.rootObj(e) != b.followed {
		return false // also for a variable that has a value from the parameter
	}
	for {
		s, ok := ast.Unparen(e).(*ast.SliceExpr)
		if !ok {
			return true
		}
		if e = s.X; !isSliceType(b.t.typeOf(e)) {
			return false
		}
	}
}

// isNumbers tells if e, with the state st, is a slice of the parameter, or in it such as
// c.ll, whose elements hold no memory.
func (b *bodyFlow) isNumbers(e ast.Expr, st flowState) bool {
	s, ok := b.t.typeOf(e).Underlying().(*types.Slice)
	return ok && !holdsVisible(s.Elem()) && b.inFollowed(e, st)
}

// offsetUse gives the use of an argument that a function uses as use says, if go2lean
// does not know that the slices in the argument are those of a caller.
func offsetUse(use memUse) memUse {
	if use&usedOffset != 0 {
		use |= usedLost
	}
	return use
}

// usesNumber tells if the only use of the unsafe.Pointer c is *(*T)(c), for a T
// with no memory: the body reads or writes a number there, and keeps nothing.
func (b *bodyFlow) usesNumber(c *ast.CallExpr) bool {
	up := func(e ast.Expr) ast.Node {
		for {
			p, ok := b.parent[e].(*ast.ParenExpr)
			if !ok {
				return b.parent[e]
			}
			e = p
		}
	}
	conv, ok := up(c).(*ast.CallExpr)
	if !ok || !b.t.info.Types[conv.Fun].IsType() {
		return false
	}
	star, ok := up(conv).(*ast.StarExpr)
	if !ok || holdsVisible(b.t.typeOf(star)) {
		return false
	}
	// Not &*(*T)(c), nor a slice of an array there.
	switch p := up(star).(type) {
	case *ast.UnaryExpr:
		return p.Op != token.AND
	case *ast.SelectorExpr, *ast.IndexExpr, *ast.SliceExpr:
		return false
	}
	return true
}

// localAddr gives x if e is &x for a local variable x, or nil.
func (b *bodyFlow) localAddr(e ast.Expr) ast.Expr {
	u, ok := ast.Unparen(e).(*ast.UnaryExpr)
	if !ok || u.Op != token.AND || b.localVar(u.X) == nil {
		return nil
	}
	return ast.Unparen(u.X)
}

// into gives the use of the value i of n values, for an assignment to lhs:
// a local variable takes it, or a field of one. Any other place keeps it.
func (b *bodyFlow) into(lhs []ast.Expr, i, n int, st flowState, flow flowTo) (use memUse) {
	t := b.t
	results := st.results
	if st.results = 0; len(lhs) == n {
		lhs, results = lhs[i:i+1], 0
	} else {
		st.direct = false
	}
	for i, l := range lhs {
		if id, ok := l.(*ast.Ident); ok && id.Name == "_" {
			continue
		}
		if results == 0 && !holdsVisible(t.typeOf(l)) || results != 0 && results&resultBit(i) == 0 {
			continue
		}
		to := st
		for done := false; !done; {
			switch x := ast.Unparen(l).(type) {
			case *ast.SelectorExpr:
				if s := t.info.Selections[x]; s == nil || s.Indirect() {
					use |= b.store(l, 1, st, flow)
					done = true
					break
				}
				l, to.direct = x.X, false
			case *ast.IndexExpr:
				if _, ok := t.typeOf(x.X).Underlying().(*types.Array); !ok {
					use |= b.store(l, 1, st, flow)
					done = true
					break
				}
				l, to.direct = x.X, false
			case *ast.Ident:
				v, _ := t.info.ObjectOf(x).(*types.Var)
				if v == nil || isGlobalVar(v) || !within(b.fd, v.Pos()) { // litWrites: a variable around the literal
					return use | b.lost()
				}
				flow(v, to)
				done = true
			default:
				use |= b.store(l, 1, st, flow)
				done = true
			}
		}
	}
	return use
}

// inLit tells if n is in a function literal of the body.
func (b *bodyFlow) inLit(n ast.Node) bool {
	for ; n != nil; n = b.parent[n] {
		if _, ok := n.(*ast.FuncLit); ok {
			return true
		}
	}
	return false
}

// method gives the use of e in the method e.M: sel. A value of the method
// that is not called is a use that is not known.
func (b *bodyFlow) method(sel *ast.SelectorExpr, e ast.Expr, st flowState, flow flowTo) memUse {
	var fun ast.Expr = sel
	for {
		p, ok := b.parent[fun].(*ast.ParenExpr)
		if !ok {
			break
		}
		fun = p
	}
	c, ok := b.parent[fun].(*ast.CallExpr)
	if !ok || c.Fun != fun {
		if when := b.valueRuns(fun); when == runsLate || when == runsKept && b.canRunLate() {
			return b.lost() | usedLater // as at says for a function literal
		}
		return b.lost()
	}
	// A method with a pointer receiver on a value gets its address.
	if !holdsVisible(b.t.typeOf(e)) && !st.shared {
		return 0
	}
	use, result := b.callUse(c, e, 0, st, flow)
	if result != 0 && use&usedKeep == 0 {
		to := flowState{shared: true, opaque: st.opaque, whole: st.whole, from: st.from, other: st.other}
		if resultCount(b.t.typeOf(c)) > 1 {
			to.results = b.t.resultBits(c, result)
		}
		use |= b.use(c, to.result(b.t, c), flow)
	}
	return use
}

// bothKinds is a call whose results can all hold the memory of the argument.
const bothKinds = usedResult | usedHidden

// arg gives the use of e, an argument of the call c, and which results can hold
// the memory of e (usedResult, usedHidden).
func (b *bodyFlow) arg(c *ast.CallExpr, e ast.Expr, st flowState, flow flowTo) (use, result memUse) {
	t := b.t
	i := slices.Index(c.Args, e)
	if i < 0 {
		return b.lost(), 0
	}
	if resultCount(t.typeOf(e)) > 1 { // f(g(s)) for a g with two results
		if fn := t.callee(c); fn == nil || fn.Pkg() == nil || !t.readsAll(fn) {
			return b.lost(), 0
		}
	}
	if tv := t.info.Types[c.Fun]; tv.IsType() {
		if isUintptr(t.typeOf(e)) && !holdsVisible(tv.Type) {
			return b.lost(), 0 // the address as another integer
		}
		if isUnsafePointer(t.typeOf(e)) && holdsNode(tv.Type) {
			return b.lost(), 0 // (*P)(x) for a //lean:heap type P: no use of a node is followed (issue #1168)
		}
		return 0, bothKinds
	}
	if id := identOf(c.Fun); id != nil {
		if bi, ok := t.info.Uses[id].(*types.Builtin); ok {
			switch bi.Name() {
			case "len", "cap", "print", "println", "Sizeof", "Alignof", "Offsetof":
				return 0, 0
			case "append":
				if i > 0 {
					if c.Ellipsis.IsValid() && !b.elemsHold(e) {
						return 0, 0
					}
					// The memory after the end of the first argument takes it too.
					return b.appendSink(c, st, flow), bothKinds
				}
				if st.whole && b.mayBeParam(t.typeOf(e)) {
					return usedWrite | usedAppend, bothKinds
				}
				return usedWrite, bothKinds
			case "copy":
				if i == 0 {
					return usedWrite, 0
				}
				if !b.elemsHold(e) {
					return 0, 0
				}
				return b.sink(c.Args[0], st, flow), 0
			case "delete", "clear", "close":
				if i == 0 {
					return usedWrite, 0
				}
			case "panic":
				if b.recovered {
					return 0, 0
				}
			}
			return b.lost(), 0 // also panic: recover gives the value back
		}
	}
	fn := t.callee(c)
	if fn != nil && fn.Type().(*types.Signature).Recv() != nil {
		i++
	}
	return b.callUse(c, e, i, st, flow)
}

// mayBeParam tells if a slice of type ty can be the parameter that param
// follows, or a part of it or of what it points to, and not one of the slices
// that have it as an element.
func (b *bodyFlow) mayBeParam(ty types.Type) bool {
	seen := map[types.Type]bool{}
	if b.followed == nil {
		return true
	}
	for p := b.followed.Type(); !seen[p]; {
		if seen[p] = true; pointsInto(ty, p) {
			return true
		}
		ptr, ok := p.Underlying().(*types.Pointer)
		if !ok {
			return false
		}
		p = ptr.Elem()
	}
	return true
}

// pastLen tells if the slice expression e can have elements after the length of its operand:
// s[:cap(s)], or s[:n] for an n that is not visibly at most len(s) (issue #1516). A read there
// is as bad as a write: the model does not have the memory, so it gives two calls the same
// result.
func (b *bodyFlow) pastLen(e *ast.SliceExpr) bool {
	if !isSliceType(b.t.typeOf(e.X)) || e.High == nil || b.atMostLen(e.X, e.High) {
		return false // the length of an array is its capacity, and s[i:] ends at len(s)
	}
	return !e.Slice3 || !b.atMostLen(e.X, e.Max)
}

// atMostLen tells if n is visibly at most len(s): a zero, len(s), len(s)-1, len(s)/2, a min
// with one of these, the index of a range over s, or a variable that only has such a value.
func (b *bodyFlow) atMostLen(s, n ast.Expr) bool {
	t := b.t
	if v := t.info.Types[n].Value; v != nil {
		return constant.Sign(constant.ToInt(v)) == 0
	}
	switch x := ast.Unparen(n).(type) {
	case *ast.Ident:
		v, _ := t.info.Uses[x].(*types.Var)
		root := b.rootVar(s)
		if v == nil || root == nil || slices.ContainsFunc(b.uses[root], b.assigned) || slices.ContainsFunc(b.uses[v], b.assigned) {
			return false
		}
		if isIdent(s) && b.rangeIndex(v, s) {
			return true
		}
		vals, all := b.valuesOf(v)
		return all && isIdent(s) && b.atMostLen(s, vals[0])
	case *ast.BinaryExpr:
		v := t.info.Types[x.Y].Value
		if v == nil || constant.Sign(constant.ToInt(v)) < 0 {
			return false
		}
		return slices.Contains([]token.Token{token.SUB, token.QUO, token.SHR}, x.Op) && b.atMostLen(s, x.X)
	case *ast.CallExpr:
		id, _ := ast.Unparen(x.Fun).(*ast.Ident)
		if id == nil {
			return false
		}
		if _, ok := t.info.Uses[id].(*types.Builtin); !ok {
			return false
		}
		if id.Name == "min" {
			return slices.ContainsFunc(x.Args, func(a ast.Expr) bool { return b.atMostLen(s, a) })
		}
		return id.Name == "len" && t.samePlace(s, x.Args[0])
	}
	return false
}

// rangeIndex tells if v is i in for i := range s.
func (b *bodyFlow) rangeIndex(v *types.Var, s ast.Expr) (found bool) {
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if r, ok := n.(*ast.RangeStmt); ok && r.Key != nil && r.Tok == token.DEFINE {
			id, ok := r.Key.(*ast.Ident)
			found = found || ok && b.t.info.Defs[id] == v && b.t.samePlace(r.X, s)
		}
		return !found
	})
	return found
}

// samePlace tells if a and b are the same variable, or the same field of one.
func (t *translator) samePlace(a, b ast.Expr) bool {
	switch a := ast.Unparen(a).(type) {
	case *ast.Ident:
		b, ok := ast.Unparen(b).(*ast.Ident)
		return ok && t.info.Uses[a] != nil && t.info.Uses[a] == t.info.Uses[b]
	case *ast.SelectorExpr:
		b, ok := ast.Unparen(b).(*ast.SelectorExpr)
		return ok && t.info.Uses[a.Sel] == t.info.Uses[b.Sel] && t.samePlace(a.X, b.X)
	}
	return false
}

// lenOf tells if e is only the argument of len or cap, which use none of its memory.
func (b *bodyFlow) lenOf(e ast.Expr) bool {
	c, ok := b.outer(e).(*ast.CallExpr)
	if !ok {
		return false
	}
	id, _ := ast.Unparen(c.Fun).(*ast.Ident)
	if id == nil {
		return false
	}
	_, ok = b.t.info.Uses[id].(*types.Builtin)
	return ok && (id.Name == "len" || id.Name == "cap")
}

// pastEnd are the functions of the standard library that write after the end of a slice, up
// to its capacity, or that give a slice with that memory: the argument (the receiver is 0).
var pastEnd = map[string]int{
	"bytes.NewBuffer": 0, "(*bufio.Scanner).Buffer": 1, "(*math/big.Int).SetBits": 1,
	"(*regexp.Regexp).Expand": 1, "(*regexp.Regexp).ExpandString": 1,
	"slices.Insert": 0, "slices.Replace": 0,
	"reflect.Append": 0, "reflect.AppendSlice": 0, "(reflect.Value).Slice": 0, "(reflect.Value).Slice3": 0, "(reflect.Value).SetLen": 0,
	"(crypto/cipher.AEAD).Seal": 1, "(crypto/cipher.AEAD).Open": 1,
}

// paramIndex gives the index of the parameter e of the function.
func (b *bodyFlow) paramIndex(e ast.Expr) (int, bool) {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return 0, false
	}
	for i, p := range allParams(b.t.funcObj(b.fd).Type().(*types.Signature)) {
		if b.t.info.Uses[id] == p {
			return i, true
		}
	}
	return 0, false
}

// callUse gives the use of e, the argument j (the receiver is 0) of a call
// that is not a builtin or a conversion, and which results can hold the memory
// of e.
func (b *bodyFlow) callUse(c *ast.CallExpr, e ast.Expr, j int, st flowState, flow flowTo) (use, result memUse) {
	use, result = b.calleeUse(c, e, j, st, flow)
	if fn := b.t.callee(c); fn != nil && st.whole {
		recv := fn.Type().(*types.Signature).Recv()
		arg, past := pastEnd[fn.Origin().FullName()]
		if !past && fn.Pkg() != nil && fn.Pkg() != b.t.pkg && !b.t.isDep(fn.Pkg()) && strings.HasPrefix(fn.Name(), "Append") {
			past = true // slices.AppendSeq(b, …), t.AppendFormat(b, …)
			if recv != nil {
				arg = 1
			}
		}
		if past && arg == j || j > 0 && recv != nil && types.IsInterface(recv.Type()) && appendsByName(fn) {
			use |= usedWrite | usedAppend
		}
	}
	if use&textLost == usedText || (st.other || st.from != nil) && b.textOf(c, e) {
		if use&usedTextKeep == 0 {
			use &^= usedText
		}
		use |= b.text(c)
	}
	if fn := b.t.callee(c); fn != nil && fn.FullName() == "(reflect.Value).Convert" {
		use |= usedRetyped // a *S as a *T, for two structs with the same fields
	}
	if b.libraryHolds(c, e, j) {
		use |= usedHeld
	}
	if result != 0 {
		ty := b.t.typeOf(c)
		for i, n := 0, resultCount(ty); i < n; i++ {
			if _, ok := resultType(ty, i).Underlying().(*types.Signature); ok && result&usedHidden != 0 {
				if b.ranged(c) {
					return use, result
				}
				return use | b.lost(), 0 // an iterator over the memory
			}
		}
	}
	return use, result
}

// ranged tells if the result of the call c is only the iterator of a loop: for x := range
// bytes.Lines(s).
func (b *bodyFlow) ranged(c *ast.CallExpr) bool {
	r, ok := b.parent[c].(*ast.RangeStmt)
	return ok && r.X == c
}

func resultCount(ty types.Type) int {
	if tup, ok := ty.(*types.Tuple); ok {
		return tup.Len()
	}
	return 1
}

func resultType(ty types.Type, i int) types.Type {
	if tup, ok := ty.(*types.Tuple); ok {
		return tup.At(i).Type()
	}
	return ty
}

// lost gives the use of memory that goes to a place in the body that go2lean does not
// follow. If the body can give memory another type, it can do so with what it takes
// from there: in f := func() *string { return (*string)(unsafe.Pointer(&b)) }, the
// result of f.
func (b *bodyFlow) lost() memUse {
	if b.t.retypes(b.t.funcObj(b.fd)) {
		return usedLost | usedAway | usedRetyped | textLost
	}
	return usedLost | usedAway
}

func (b *bodyFlow) calleeUse(c *ast.CallExpr, e ast.Expr, j int, st flowState, flow flowTo) (use, result memUse) {
	t := b.t
	if b.onCall != nil {
		b.onCall(c, e)
	}
	fn := t.callee(c)
	if fn == nil {
		return b.funcUse(c.Fun, j, len(c.Args), st, flow), 0
	}
	fn = fn.Origin()
	recv := fn.Type().(*types.Signature).Recv()
	if fn.Pkg() == nil {
		return t.namedUse(fn.Name(), 0) & methodUse, 0 // err.Error()
	}
	if fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
		if recv != nil && types.IsInterface(recv.Type()) {
			use = b.dynamicUse(c, fn, j)
		} else {
			use = t.paramUse(fn, j)
			if use&usedCapIf != 0 {
				use = use&^usedCapIf | usedCap
			}
			if st.elem {
				use &^= usedPast // the elements after it, of a slice that the caller has
			}
			ps := allParams(fn.Type().(*types.Signature))
			if len(ps) > 0 && t.hidesReader(fn, ps[min(j, len(ps)-1)].Type()) && b.runsHidden(fn) {
				use |= usedWrite | usedLater
			}
			if t.samePointers(b.fd, fn, ps[min(j, len(ps)-1)]) {
				use = usedWrite
			}
			if !b.inFollowed(e, st) {
				use = offsetUse(use)
			}
			if use&usedDynamic != 0 && fn.Pkg() != t.pkg {
				if use&usedHook != 0 {
					use |= t.hookUse(nil, t.typeOf(e))
				}
				return use&^bothKinds | b.importedDynamic(c), use & bothKinds
			}
		}
		if use&usedAway != 0 {
			use |= b.lost() // this body can take it from there
		}
		// An opaque part of the parameter holds the memory of e, if e is not a
		// parameter with the same type.
		if use&opaqueResult != 0 {
			use |= bothKinds
		}
		if use&opaqueWrite != 0 && !(st.direct && types.Identical(t.typeOf(e), paramType(fn, c, j))) {
			use |= b.lost()
		}
		use &^= opaqueResult
		if !st.whole {
			use &^= usedAppend
		}
		if use&usedCalls != 0 {
			use |= t.methodUses(t.typeOf(e), true)
		}
		if use&usedHook != 0 && fn.Pkg() != t.pkg {
			use |= t.hookUse(nil, t.typeOf(e))
		}
		if use&usedGiven != 0 {
			use &^= usedGiven
			for _, a := range recvArgs(t, c) {
				if hiding(t.typeOf(a), func() bool { return false }) {
					use |= b.funcUse(a, -1, 0, st, flow)
				}
			}
		}
		return use &^ bothKinds, use & bothKinds
	}
	if b.runsLate(fn) || j == 0 && b.lateMethod(fn) {
		return usedWrite | usedLater, 0
	}
	if use = b.callsBack(c, e, st, flow); use&usedKeep != 0 {
		return use, 0
	}
	result = t.stdResults(c, fn, e)
	if b.leaks(c, fn, e) {
		return use | b.lost(), result
	}
	if t.otherModule(fn.Pkg()) {
		// What it does with the argument is not known. It can put it in another
		// argument that has a place for it.
		for _, a := range recvArgs(t, c) {
			if a != e && t.canStore(t.typeOf(a), t.typeOf(e), false) {
				use |= b.sink(a, st, flow)
			}
		}
		return use | usedWrite, result
	}
	if t.takesInterface(c) && t.holdsInterface(t.typeOf(e)) {
		use |= usedCalls // the caller can know the type of the value
	}
	r, ok := stdReadsOf(fn)
	if !ok && !t.keepsArgs(fn) && j > 0 && methodKeeps(fn) {
		if r := recvArgs(t, c)[0]; r != e && t.canStore(t.typeOf(r), t.typeOf(e), true) {
			return use | usedWrite | b.sink(r, st, flow), result
		}
	}
	if !ok && t.keepsArgs(fn) {
		// It can keep the argument in each other one.
		for _, a := range recvArgs(t, c) {
			if a != e && t.canStore(t.typeOf(a), t.typeOf(e), true) {
				use |= b.sink(a, st, flow)
			}
		}
		return use | usedWrite, result
	}
	if !ok && t.takesHook(c, fn, e) {
		use |= t.hookUse(fn, t.typeOf(e)) | usedHook // io.ReadFull(r, s) gives s to r.Read
	}
	if len(r.calls) > 0 || recv != nil && types.IsInterface(recv.Type()) {
		use |= usedHook
		if t.takesCode(t.funcObj(b.fd).Type().(*types.Signature)) {
			use |= usedCalls // a method that only the caller sees can get the memory
		}
	}
	for _, m := range r.calls {
		use |= inError(t.namedUse(m, 1)) & methodUse // a method of the program gets the memory
	}
	if recv != nil && types.IsInterface(recv.Type()) {
		use |= t.namedUse(fn.Name(), j) & methodUse // io.Writer.Write of a type of the program
	}
	switch {
	case use&usedKeep != 0:
		return use, 0
	case ok && (j < r.from || r.to > 0 && j >= r.to):
		return use | usedWrite, result
	case ok && j == 0 && recv != nil && types.IsInterface(recv.Type()):
		return use | usedWrite, result // what the method does with its value is not known
	case fn.FullName() == "errors.As" && j == 1 && b.localAddr(e) != nil:
		return use, 0 // an assignment to the variable, and not to what it points to
	case fn.FullName() == "errors.As" && j == 0:
		return use | b.sink(c.Args[1], st, flow), result
	case fn.FullName() == "fmt.Errorf":
		if wrapped(t.typeOf(e), c.Ellipsis.IsValid()) {
			return use, bothKinds
		}
		return use, 0
	case ok && r.elems && st.direct && b.elemsOpaque(e):
		return use, result | opaqueResult
	case ok && (r.alias || b.asReader && fn.FullName() == "bytes.NewReader" || r.elems && b.keepsIn(paramType(fn, c, j), e)):
		return use, result
	case ok:
		return use, 0
	case strings.HasPrefix(fn.Name(), "Append") || recv != nil && fn.Name() == "Sum":
		if st.whole && (recv == nil && j == 0 || recv != nil && j == 1) {
			use |= usedAppend
		}
		return use | usedWrite, result
	case !t.modelsCall(c):
		return use | usedWrite, result
	}
	written := t.inoutArgs(c)
	for _, a := range written {
		if a.Pos() <= e.Pos() && e.End() <= a.End() {
			return use | usedWrite, result
		}
	}
	if len(written) > 0 && b.keepsIn(paramType(fn, c, j), e) {
		// What it writes can keep e (sync.Map.Store), or the elements of e.
		for _, a := range written {
			if t.canStore(t.typeOf(a), t.typeOf(e), true) {
				use |= b.sink(a, st, flow)
			}
		}
	}
	return use, result
}

// keepsIn tells if a function that keeps the value or the elements of its
// argument e keeps memory of it. A slice or a map in a parameter of a type for
// one gives only its elements.
func (b *bodyFlow) keepsIn(param types.Type, e ast.Expr) bool {
	switch param.Underlying().(type) {
	case *types.Slice, *types.Map:
		return b.elemsHold(e)
	}
	tp, ok := param.(*types.TypeParam)
	return !ok || !isCollection(tp) || b.elemsHold(e)
}

// isCollection tells if each type argument of tp is a slice or a map.
func isCollection(tp *types.TypeParam) bool {
	switch typeparamsCore(tp).(type) {
	case *types.Slice, *types.Map:
		return true
	}
	return false
}

// typeparamsCore gives the underlying type of the constraint of tp if it has one
// type, as ~[]E.
func typeparamsCore(tp *types.TypeParam) types.Type {
	i, ok := tp.Constraint().Underlying().(*types.Interface)
	if !ok || i.NumEmbeddeds() != 1 {
		return nil
	}
	if u, ok := i.EmbeddedType(0).(*types.Union); ok && u.Len() == 1 {
		return u.Term(0).Type().Underlying()
	}
	return i.EmbeddedType(0).Underlying()
}

// paramType gives the type of the parameter j of fn (the receiver is 0) for
// the call c.
func paramType(fn *types.Func, c *ast.CallExpr, j int) types.Type {
	sig := fn.Type().(*types.Signature)
	ps := allParams(sig)
	if sig.Variadic() && !c.Ellipsis.IsValid() && j >= len(ps)-1 {
		// One of the values of a variadic parameter.
		if s, ok := ps[len(ps)-1].Type().Underlying().(*types.Slice); ok {
			return s.Elem()
		}
		j = len(ps) - 1
	}
	return ps[j].Type()
}

func isUintptr(ty types.Type) bool {
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Kind() == types.Uintptr
}

// wrapped tells if fmt.Errorf can keep a value of type ty for %w: if it can
// be an error. With slice, ty is the type of the slice of the values.
func wrapped(ty types.Type, slice bool) bool {
	if s, ok := ty.Underlying().(*types.Slice); ok && slice {
		ty = s.Elem()
	}
	e := types.Universe.Lookup("error").Type().Underlying().(*types.Interface)
	return isTypeParam(ty) || types.IsInterface(ty) || types.Implements(ty, e)
}

// dynamicUse gives what the call c of the interface method fn can do with its
// argument j. The call is known if the value is a parameter of the function
// and its type is an interface of the package. In the
// translated code the value then has a type of the package (there is no other
// case in the model), so the method is one of the methods of the package and
// of its imports with that name. A trusted body can make other values: one
// of this package needs a conversion that opensMethod finds, and one of a
// package that imports this one sees usedDynamic.
func (b *bodyFlow) dynamicUse(c *ast.CallExpr, fn *types.Func, j int) memUse {
	t := b.t
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return b.lost()
	}
	n, ok := types.Unalias(t.typeOf(sel.X)).(*types.Named)
	if !ok || n.Obj().Pkg() != t.pkg || t.opensMethod(fn) {
		return b.lost()
	}
	if _, ok := b.paramIndex(sel.X); !ok {
		return b.lost()
	}
	for _, id := range b.uses[t.info.Uses[ast.Unparen(sel.X).(*ast.Ident)].(*types.Var)] {
		if b.assigned(id) {
			return b.lost()
		}
	}
	return usedDynamic | t.namedUse(fn.Name(), j)
}

// importedDynamic gives the use of an argument of the call c of a function of
// another package that gives the argument to a method of an interface value
// (usedDynamic). This package can give it a value with any of its methods, a value of an
// argument with a type of a third package (issue #911), one that a function in an argument gives,
// or a value of the library whose methods go2lean does not know.
func (b *bodyFlow) importedDynamic(c *ast.CallExpr) memUse {
	t := b.t
	for _, a := range recvArgs(t, c) {
		n, ok := types.Unalias(t.typeOf(a)).(*types.Named)
		if p, isPtr := types.Unalias(t.typeOf(a)).(*types.Pointer); isPtr {
			n, ok = types.Unalias(p.Elem()).(*types.Named)
		}
		if ok && (n.Obj().Pkg() != t.pkg && !t.isDep(n.Obj().Pkg()) || t.embeds(n)) || t.holdsInterface(t.typeOf(a)) || holdsCode(t.typeOf(a)) {
			return b.lost()
		}
	}
	use := usedWrite
	methods := t.allMethods()
	for _, a := range recvArgs(t, c) {
		methods = append(methods, t.depMethodsIn(t.typeOf(a))...)
	}
	for _, m := range methods {
		for i := range allParams(m.Type().(*types.Signature)) {
			use |= offsetUse(t.paramUse(m, i)) & (methodUse &^ usedWrite)
			if t.paramUse(m, i)&usedGiven != 0 {
				use |= b.lost()
			}
		}
	}
	return use
}

// depMethodsIn gives the methods of the types of other packages of the program in ty.
func (t *translator) depMethodsIn(ty types.Type) (out []*types.Func) {
	typesIn(ty, func(ty types.Type) {
		if n, ok := ty.(*types.Named); ok && n.Obj().Pkg() != nil && t.isDep(n.Obj().Pkg()) {
			for m := range n.Origin().Methods() {
				out = append(out, m)
			}
		}
	})
	return out
}

// namedUse gives what the methods with the name in the program that this
// package sees can do with their argument j.
func (t *translator) namedUse(name string, j int) (use memUse) {
	for _, m := range t.namedMethods(name) {
		use |= offsetUse(t.paramUse(m, j))
	}
	return use
}

// namedMethods gives the methods with the name of the types of the program that
// this package sees.
func (t *translator) namedMethods(name string) []*types.Func {
	if t.methodsNamed == nil {
		t.methodsNamed = map[string][]*types.Func{}
		for _, p := range append(t.programImports(), t.pkg) {
			for _, n := range p.Scope().Names() {
				ty, ok := types.Unalias(p.Scope().Lookup(n).Type()).(*types.Named)
				if !ok || types.IsInterface(ty) {
					continue
				}
				for i := 0; i < ty.NumMethods(); i++ {
					m := ty.Method(i)
					t.methodsNamed[m.Name()] = append(t.methodsNamed[m.Name()], m)
				}
			}
		}
	}
	return t.methodsNamed[name]
}

// assigned tells if the variable id gets a value there or can get one through
// its address.
func (b *bodyFlow) assigned(id *ast.Ident) bool { return b.setsPlace(id) }

// setsPlace is assigned for the variable or the field e.
func (b *bodyFlow) setsPlace(e ast.Expr) bool {
	for {
		switch p := b.parent[e].(type) {
		case *ast.ParenExpr:
			e = p
		case *ast.AssignStmt:
			return slices.Contains(p.Lhs, e)
		case *ast.UnaryExpr:
			return p.Op == token.AND
		case *ast.RangeStmt:
			return p.X != e
		case *ast.IncDecStmt:
			return true
		default:
			return false
		}
	}
}

// opensMethod tells if the package can make a value of one of its
// interfaces with the method fn from a value of a type that it does not
// know: with a type assertion or a type switch, or from an interface of the
// standard library or of another package, an interface with no name or a type
// parameter that has the method, or if it has a value with such a method
// that the program does not declare (sort.IntSlice, also embedded).
func (t *translator) opensMethod(fn *types.Func) bool {
	if t.openMethods == nil {
		t.openMethods = map[string][]types.Type{}
		add := func(m types.Object) { t.openMethods[m.Name()] = append(t.openMethods[m.Name()], m.Type()) }
		open := func(ty types.Type) {
			if ty == nil {
				return
			}
			if i, ok := ty.Underlying().(*types.Interface); ok {
				for k := 0; k < i.NumMethods(); k++ {
					add(i.Method(k))
				}
			}
		}
		seen := map[types.Type]bool{}
		value := func(ty types.Type) {
			ty = types.Unalias(ty)
			if ty == nil || seen[ty] {
				return
			}
			seen[ty] = true
			if types.IsInterface(ty) || isTypeParam(ty) {
				return
			}
			if _, ok := ty.Underlying().(*types.Pointer); !ok {
				ty = types.NewPointer(ty) // has the methods of ty too
			}
			set := types.NewMethodSet(ty)
			for i := 0; i < set.Len(); i++ {
				if m := set.At(i).Obj(); m.Pkg() != t.pkg && !t.isDep(m.Pkg()) {
					add(m)
				}
			}
		}
		for _, o := range t.info.Defs {
			if v, ok := o.(*types.Var); ok {
				value(v.Type())
			}
		}
		for e, tv := range t.info.Types {
			if tup, ok := tv.Type.(*types.Tuple); ok {
				for i := 0; i < tup.Len(); i++ {
					value(tup.At(i).Type())
				}
			} else if tv.IsValue() {
				value(tv.Type)
			}
			switch e := e.(type) {
			case *ast.TypeAssertExpr:
				if e.Type != nil {
					open(t.typeOf(e.Type))
				}
				continue
			case *ast.InterfaceType:
				continue // the declaration of an interface
			}
			if tv.Type == nil {
				continue
			}
			ty := types.Unalias(tv.Type)
			if n, ok := ty.(*types.Named); isError(ty) || ok && n.Obj().Pkg() == t.pkg {
				continue
			}
			open(ty)
		}
		for _, f := range t.files {
			ast.Inspect(f, func(n ast.Node) bool {
				if s, ok := n.(*ast.TypeSwitchStmt); ok {
					for _, c := range s.Body.List {
						for _, e := range c.(*ast.CaseClause).List {
							open(t.typeOf(e))
						}
					}
				}
				return true
			})
		}
	}
	generic := func(ty types.Type) bool { return hasTypeParam(ty, map[types.Type]bool{}) }
	return slices.ContainsFunc(t.openMethods[fn.Name()], func(ty types.Type) bool {
		return generic(fn.Type()) || generic(ty) || types.Identical(ty, fn.Type())
	})
}

// stdReadsOf gives the entry of stdReads of fn.
func stdReadsOf(fn *types.Func) (readOnly, bool) {
	r, ok := stdReads[fn.Pkg().Path()+"."+funcKey(fn)]
	if !ok && fn.Type().(*types.Signature).Recv() == nil {
		r, ok = stdReads[fn.Pkg().Path()+".*"]
	}
	return r, ok
}

// readsAll tells if the function fn of the standard library only reads each of
// its arguments, and gives none back.
func (t *translator) readsAll(fn *types.Func) bool {
	r, ok := stdReadsOf(fn)
	return ok && !r.alias && !r.elems && r.from == 0 && r.to == 0 && r.calls == nil && fn.Name() != "Errorf"
}

// elemsHold tells if the elements of the slice or the map e hold memory: a
// copy of it then shares that memory.
func (b *bodyFlow) elemsHold(e ast.Expr) bool {
	switch u := b.t.typeOf(e).Underlying().(type) {
	case *types.Slice:
		return holdsVisible(u.Elem())
	case *types.Map:
		return holdsVisible(u.Key()) || holdsVisible(u.Elem())
	}
	return true
}

// elemsOpaque tells if the memory in the elements of the slice e is only in
// opaque values.
func (b *bodyFlow) elemsOpaque(e ast.Expr) bool {
	s, ok := b.t.typeOf(e).Underlying().(*types.Slice)
	return ok && opaque(s.Elem())
}

// modelsCall tells if go2lean has a model of the call c of a function of
// the standard library: then inoutArgs gives what it writes.
func (t *translator) modelsCall(c *ast.CallExpr) bool {
	if t.stateOpOf(c) != nil {
		return true
	}
	if _, ok := t.bigMethodOf(c); ok {
		return true
	}
	fn := t.callee(c)
	if fn == nil {
		return false // a method expression: json.RawMessage.MarshalJSON(m)
	}
	m, ok := t.stdModel(fn)
	return ok && !m.sortIface
}

// callsBack gives what the code of the program that the call c of a function of
// another module or of the standard library can run does with the memory of
// its argument e: a function argument gets an element of e, or the library
// calls a method of a value in e (fmt.Sprint calls String).
func (b *bodyFlow) callsBack(c *ast.CallExpr, e ast.Expr, st flowState, flow flowTo) (use memUse) {
	t := b.t
	// re.ReplaceAllFunc(src, f) gives f parts of src, and none of re.
	sel, isRecv := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	isRecv = isRecv && ast.Unparen(sel.X) == ast.Unparen(e) && isFixed(t.typeOf(e))
	for _, a := range c.Args {
		if s, ok := t.typeOf(a).Underlying().(*types.Signature); ok && a != e && !isRecv {
			for i := 0; i < s.Params().Len(); i++ {
				if holdsVisible(s.Params().At(i).Type()) {
					use |= b.funcUse(a, -1, 0, st, flow)
					break
				}
			}
		}
	}
	if t.takesInterface(c) {
		fn := t.callee(c)
		known := t.onlyReads(fn, c) && !t.writesArg(fn, c, e)
		if fn != nil && fn.FullName() == "reflect.ValueOf" {
			// reflect.ValueOf(x).Kind() calls no method of x.
			if up, ok := b.parent[c].(*ast.SelectorExpr); ok {
				m, isFunc := t.info.Uses[up.Sel].(*types.Func)
				if isFunc {
					_, known = stdReadsOf(m)
				}
			}
		}
		use |= t.methodUses(t.typeOf(e), known)
	}
	return use
}

// methodUses gives what the methods of a value in a value of type ty can do
// with their receiver: usedWrite, usedKeep and usedLater. In an interface the
// value can be of each type of the package. With known the library calls only
// the methods of libraryCalls.
func (t *translator) methodUses(ty types.Type, known bool) (use memUse) {
	visit := func(m *types.Func) {
		if !known || libraryCalls[m.Name()] {
			use |= offsetUse(t.paramUse(m, 0)) & methodUse
		}
	}
	t.dynMethods(ty, visit)
	if !t.holdsInterface(ty) {
		return use
	}
	// Each call of the library with an interface asks for all the methods, so
	// the result stays until the uses of one change.
	if all, ok := t.allUses[known]; ok {
		if t.asked != nil {
			t.asked[nil] = true
		}
		return use | all
	}
	own, asked := use, t.asked
	use, t.asked = 0, nil
	for _, m := range t.allMethods() {
		visit(m)
	}
	if t.allUses == nil {
		t.allUses = map[bool]memUse{}
	}
	t.allUses[known] = use
	if t.asked = asked; asked != nil {
		asked[nil] = true
	}
	return own | use
}

// libraryCalls are the methods of a value of the program that the functions
// of stdReads and the functions with a model can call.
var libraryCalls = map[string]bool{"Error": true, "Format": true, "GoString": true, "String": true, "Is": true, "As": true, "Unwrap": true,
	"MarshalJSON": true, "MarshalText": true, "MarshalXML": true, "MarshalXMLAttr": true, "IsZero": true,
	"Len": true, "Less": true, "Swap": true, "Read": true, "Write": true, "Set": true, "LogValue": true, "Lock": true, "Unlock": true}

// readOnly is an entry of stdReads.
type readOnly struct {
	alias bool // a result can share the memory of an argument
	elems bool // a result has the elements of an argument, but not its memory
	from  int  // the first argument that it only reads (the receiver is 0)
	to    int  // the first argument after these, or 0
	// calls are methods that can get the memory of the argument. The rule for
	// them is that they do not write it, but one of the program can.
	calls []string
}

// stdReads are the functions of the standard library with no model, or not
// for each use, that write no memory of an argument and keep none:
// pkg.F, pkg.T.M or pkg.* for each function of the package.
var stdReads = map[string]readOnly{
	"bytes.*":                                 {alias: true},
	"bytes.Clone":                             {},
	"bytes.Join":                              {},
	"bytes.Map":                               {},
	"bytes.NewReader":                         {calls: []string{"Write"}},
	"bytes.Repeat":                            {},
	"bytes.Replace":                           {},
	"bytes.ReplaceAll":                        {},
	"bytes.ToLower":                           {},
	"bytes.ToUpper":                           {},
	"bytes.ToValidUTF8":                       {},
	"compress/gzip.Writer.Write":              {from: 1},
	"crypto/ed25519.Sign":                     {},
	"crypto/ed25519.Verify":                   {},
	"crypto/hmac.Equal":                       {},
	"crypto/hmac.New":                         {from: 1},
	"crypto/md5.Sum":                          {},
	"crypto/sha1.Sum":                         {},
	"crypto/sha256.Sum224":                    {},
	"crypto/sha256.Sum256":                    {},
	"crypto/sha512.Sum384":                    {},
	"crypto/sha512.Sum512":                    {},
	"crypto/subtle.ConstantTimeCompare":       {},
	"encoding/base32.Encoding.EncodeToString": {},
	"encoding/base64.Encoding.EncodeToString": {},
	"encoding/binary.Size":                    {},
	"encoding/binary.Uvarint":                 {},
	"encoding/binary.Varint":                  {},
	"encoding/binary.bigEndian.Uint16":        {},
	"encoding/binary.bigEndian.Uint32":        {},
	"encoding/binary.bigEndian.Uint64":        {},
	"encoding/binary.littleEndian.Uint16":     {},
	"encoding/binary.littleEndian.Uint32":     {},
	"encoding/binary.littleEndian.Uint64":     {},
	"encoding/hex.Dump":                       {},
	"encoding/hex.EncodeToString":             {},
	"encoding/json.Marshal":                   {},
	"encoding/json.MarshalIndent":             {},
	"encoding/json.Unmarshal":                 {to: 1, calls: []string{"UnmarshalJSON", "UnmarshalText"}},
	"encoding/json.Valid":                     {},
	"encoding/xml.Marshal":                    {},
	"encoding/xml.MarshalIndent":              {},
	"errors.Is":                               {},
	"errors.Join":                             {elems: true},
	"fmt.Errorf":                              {},
	"fmt.Fprint":                              {from: 1},
	"fmt.Fprintf":                             {from: 1},
	"fmt.Fprintln":                            {from: 1},
	"fmt.Print":                               {},
	"fmt.Printf":                              {},
	"fmt.Println":                             {},
	"fmt.Sprint":                              {},
	"fmt.Sprintf":                             {},
	"fmt.Sprintln":                            {},
	"hash/adler32.Checksum":                   {},
	"hash/crc32.Checksum":                     {},
	"hash/crc32.ChecksumIEEE":                 {},
	"hash/crc32.Update":                       {},
	"hash/crc64.Checksum":                     {},
	"hash/crc64.Update":                       {},
	"io.StringWriter.WriteString":             {},
	"io.Writer.Write":                         {},
	"log.Print":                               {},
	"log.Printf":                              {},
	"log.Println":                             {},
	"log/slog.Debug":                          {},
	"log/slog.Error":                          {},
	"log/slog.Info":                           {},
	"log/slog.Warn":                           {},
	"maps.All":                                {elems: true},
	"maps.Clone":                              {elems: true},
	"maps.Keys":                               {elems: true},
	"maps.Values":                             {elems: true},
	"os.File.Write":                           {},
	"os.WriteFile":                            {},
	"os/exec.Command":                         {},
	"reflect.DeepEqual":                       {},
	"reflect.TypeOf":                          {},
	"reflect.Value.IsNil":                     {},
	"reflect.Value.IsValid":                   {},
	"reflect.Value.IsZero":                    {},
	"reflect.Value.Kind":                      {},
	"reflect.Value.Len":                       {},
	"reflect.Value.NumField":                  {},
	"reflect.Value.Type":                      {},
	"reflect.ValueOf":                         {alias: true},
	"reflect.flag.Kind":                       {},
	"regexp.Match":                            {},
	"regexp.Regexp.Find":                      {alias: true},
	"regexp.Regexp.FindAll":                   {alias: true},
	"regexp.Regexp.FindIndex":                 {},
	"regexp.Regexp.FindSubmatch":              {alias: true},
	"regexp.Regexp.Match":                     {},
	"regexp.Regexp.ReplaceAll":                {},
	"slices.All":                              {elems: true},
	"slices.BinarySearch":                     {},
	"slices.BinarySearchFunc":                 {},
	"slices.Clone":                            {elems: true},
	"slices.Compare":                          {},
	"slices.Concat":                           {elems: true},
	"slices.Contains":                         {},
	"slices.ContainsFunc":                     {},
	"slices.Equal":                            {},
	"slices.EqualFunc":                        {},
	"slices.Index":                            {},
	"slices.IndexFunc":                        {},
	"slices.IsSorted":                         {},
	"slices.IsSortedFunc":                     {},
	"slices.Max":                              {elems: true},
	"slices.MaxFunc":                          {elems: true},
	"slices.Min":                              {elems: true},
	"slices.MinFunc":                          {elems: true},
	"slices.Values":                           {elems: true},
	"sort.Float64sAreSorted":                  {},
	"sort.IntsAreSorted":                      {},
	"sort.SearchFloat64s":                     {},
	"sort.SearchInts":                         {},
	"sort.SearchStrings":                      {},
	"sort.StringsAreSorted":                   {},
	"strings.*":                               {},
	"unicode/utf8.DecodeLastRune":             {},
	"unicode/utf8.DecodeRune":                 {},
	"unicode/utf8.FullRune":                   {},
	"unicode/utf8.RuneCount":                  {},
	"unicode/utf8.Valid":                      {},

	// The methods of the types of isFixed. SubexpNames gives a slice of the
	// Regexp, and a Copy has the same slice.
	"regexp.Regexp.AppendText":                 {to: 1},
	"regexp.Regexp.Copy":                       {alias: true},
	"regexp.Regexp.Expand":                     {to: 1},
	"regexp.Regexp.ExpandString":               {to: 1},
	"regexp.Regexp.FindAllIndex":               {},
	"regexp.Regexp.FindAllString":              {},
	"regexp.Regexp.FindAllStringIndex":         {},
	"regexp.Regexp.FindAllStringSubmatch":      {},
	"regexp.Regexp.FindAllStringSubmatchIndex": {},
	"regexp.Regexp.FindAllSubmatch":            {alias: true},
	"regexp.Regexp.FindAllSubmatchIndex":       {},
	"regexp.Regexp.FindReaderIndex":            {to: 1},
	"regexp.Regexp.FindReaderSubmatchIndex":    {to: 1},
	"regexp.Regexp.FindString":                 {},
	"regexp.Regexp.FindStringIndex":            {},
	"regexp.Regexp.FindStringSubmatch":         {},
	"regexp.Regexp.FindStringSubmatchIndex":    {},
	"regexp.Regexp.FindSubmatchIndex":          {},
	"regexp.Regexp.LiteralPrefix":              {},
	"regexp.Regexp.MarshalText":                {},
	"regexp.Regexp.MatchReader":                {to: 1},
	"regexp.Regexp.MatchString":                {},
	"regexp.Regexp.NumSubexp":                  {},
	"regexp.Regexp.ReplaceAllFunc":             {},
	"regexp.Regexp.ReplaceAllLiteral":          {},
	"regexp.Regexp.ReplaceAllLiteralString":    {},
	"regexp.Regexp.ReplaceAllString":           {},
	"regexp.Regexp.ReplaceAllStringFunc":       {},
	"regexp.Regexp.Split":                      {},
	"regexp.Regexp.String":                     {},
	"regexp.Regexp.SubexpIndex":                {},
	"regexp.Regexp.SubexpNames":                {alias: true},
	"strings.Replacer.Replace":                 {},
	"strings.Replacer.WriteString":             {to: 1},
	"time.*":                                   {},
	"time.Location.String":                     {},
	"time.Time.In":                             {},
}
