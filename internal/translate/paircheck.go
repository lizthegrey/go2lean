package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"
)

// pairCheck is what checkPairs needs to give the errors of a body.
type pairCheck struct {
	f      *funcCtx
	lc     *localCopies
	all    []writeAt
	writes map[ast.Node][]writeAt // by the statement
	seen   map[token.Position]bool
	lit    bool
}

const (
	pairWrite = "a write to memory that has a second name"
	pairWhy   = "in Go the write is seen through both names, and the model writes only one of two copies (use one name, or copy the memory)"
)

// checkPairs rejects the writes of a body to memory with two names that the
// other checks of copies do not follow (issue #913): two results of a call,
// two fields of a literal, or two copies of one place. writes are the writes
// of the body, and seen the positions that have an error.
func (f *funcCtx) checkPairs(lc *localCopies, writes []writeAt, seen map[token.Position]bool) {
	t := f.t
	body := lc.body
	c := &pairCheck{f: f, lc: lc, all: writes, writes: map[ast.Node][]writeAt{}, seen: seen}
	for _, w := range writes {
		c.writes[w.at] = append(c.writes[w.at], w)
	}
	fd := f.fd
	var sig *types.Signature
	var ft *ast.FuncType
	var fn *types.Func
	var inout []int
	if fd != nil && body == fd.Body {
		sig, ft, fn = f.sig, fd.Type, t.funcObj(fd)
		inout = t.inout[fn]
	} else {
		c.lit = true
		find := func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit:
				if n.Body == body {
					sig, _ = t.typeOf(n).(*types.Signature)
					ft = n.Type
				}
			case *ast.FuncDecl:
				// The Less method of a sort type, as a function literal.
				if n.Body == body {
					sig, _ = t.info.Defs[n.Name].Type().(*types.Signature)
					ft = n.Type
				}
			}
			return sig == nil
		}
		for _, file := range t.files {
			ast.Inspect(file, find)
		}
		if sig == nil {
			t.unsupportedShared(body, "a function body that the check of shared memory does not find", RuleHeap)
			return
		}
	}
	fl := t.newPairFlow(body, sig, ft, inout)
	// The body of a trusted function has no model: only its summary counts.
	// Nor is there a second error for a body that has one.
	if fd != nil && docHas(fd.Doc, "//lean:trusted") || f.hasError(body) {
		fl.run(t.globalPairs())
		f.checkFuncPairs(fl, fn, c)
		fl.checkReadResult(c)
		return
	}
	fl.check = c
	fl.run(t.globalPairs())
	f.checkFuncPairs(fl, fn, c)
	fl.checkReadResult(c)
	fl.checkPacked()
	fl.checkAppendSelf()
}

// hasError tells whether the translation has an error in the body.
func (f *funcCtx) hasError(body *ast.BlockStmt) bool {
	for _, e := range f.t.errs {
		if f.t.errorIn(e, body) {
			return true
		}
	}
	return false
}

// checkPacked rejects a call of a variadic function that writes the memory
// behind the elements of its ... parameter, as func Set(a ...*T) { a[0].n =
// 5 } does: Go puts the arguments in a new slice, but the memory behind them
// is that of the caller, and the model does not give it back.
func (fl *pairFlow) checkPacked() {
	t := fl.t
	ast.Inspect(fl.body, func(n ast.Node) bool {
		if _, ok := n.(*ast.FuncLit); ok {
			return false // checked on its own
		}
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		fn := t.calledFunc(c)
		if fn == nil {
			return true
		}
		k := packedParam(c, fn)
		if k < 0 || !fl.writesArg(c, k) || !t.deepWrites(fn, k) {
			return true
		}
		for _, a := range c.Args[min(fn.Type().(*types.Signature).Params().Len()-1, len(c.Args)):] {
			pos := t.fset.Position(a.Pos())
			if v := fl.value(a); (len(v.leaves) > 0 || len(v.rels) > 0) && !fl.check.seen[pos] {
				fl.check.seen[pos] = true
				t.unsupportedShared(a, "an argument of a ... parameter, where the function writes the memory behind the argument: in Go the caller sees the write, and the model loses it (give the function a slice, f(a...), or a parameter of its own)", RuleSummary)
			}
		}
		return true
	})
}

// writes checks the writes of the statement at in the state before it.
func (fl *pairFlow) writes(at ast.Node, s shareState) {
	if fl.check == nil || fl.quiet > 0 || s == nil {
		return
	}
	c := fl.check
	for _, w := range c.writes[at] {
		fl.write(w, s, false)
	}
	// A function literal can run at any time after this statement: its
	// writes to the memory of a variable around it.
	inspectHead(at, func(n ast.Node) {
		lit, ok := n.(*ast.FuncLit)
		if !ok {
			return
		}
		for _, w := range c.all {
			if !in(lit.Body, w.at) {
				continue
			}
			if r := c.f.rootVar(w.e); r == nil && w.call || r != nil && !in(lit, posNode(r.Pos())) {
				fl.write(w, s, true)
			}
		}
	})
}

// inspectHead visits the expressions of the statement n that run before the
// statements in it.
func inspectHead(n ast.Node, visit func(ast.Node)) {
	ast.Inspect(n, func(m ast.Node) bool {
		if m == nil {
			return false
		}
		if _, ok := m.(*ast.BlockStmt); ok {
			return false
		}
		if st, ok := m.(ast.Stmt); ok && m != n {
			_ = st
			return false
		}
		visit(m)
		_, lit := m.(*ast.FuncLit)
		return !lit
	})
}

// write checks the write w in the state s. later: it can run at any time
// after s.
func (fl *pairFlow) write(w writeAt, s shareState, later bool) {
	c := fl.check
	t := fl.t
	p, ok := fl.writePlace(w.e)
	var v shareVal
	if w.call {
		v = fl.value(w.e)
		pos := t.fset.Position(w.n.Pos())
		_, part := ast.Unparen(w.e).(*ast.SliceExpr)
		for _, l := range v.leaves {
			if l.srcLong && (!part || truncated(t, w.e)) && !c.seen[pos] {
				// f(x[:1]): the append writes x[1] (issue #980).
				c.seen[pos] = true
				t.unsupportedShared(w.n, "a part of a slice given to a function that appends to it: in Go the append writes the elements of "+fl.name(l.src)+" after the part, and the model writes only a copy (copy the part)", RuleSummary)
			}
		}
	}
	if !ok {
		if !w.call {
			return
		}
		// An argument that is a literal or the result of a call: the
		// memory is that of its parts (issue #980).
		for _, l := range v.leaves {
			w.level = deepLevels
			fl.writeTo(l.src, w, s, later)
		}
		s.lookup().shares(v, func(r sharePair) {
			if pos := t.fset.Position(w.n.Pos()); (!w.appends || r.aLong || r.bLong) && !c.seen[pos] {
				c.seen[pos] = true
				t.unsupportedShared(w.n, pairWrite+" in the same argument: "+pairWhy, RuleHeap)
			}
		})
		return
	}
	fl.writeTo(p, w, s, later)
}

// writeTo checks the write w to the memory of the place p.
func (fl *pairFlow) writeTo(p sharePlace, w writeAt, s shareState, later bool) {
	c := fl.check
	f := c.f
	t := fl.t
	pos := t.fset.Position(w.n.Pos())
	if c.seen[pos] {
		return
	}
	beside := fl.readsBeside(w)
	call, isCall := w.n.(ast.Expr)
	// Also a call that writes only fields: a pointer to the same struct can be
	// another argument (issue #1581).
	isCall = isCall && (!w.appends || w.call) && !isPlaceWrite(w)
	if c, ok := call.(*ast.CallExpr); ok && fl.t.isBuiltinAppend(c) {
		isCall = false // append reads its arguments before it writes
	}
	if !w.appends && slices.ContainsFunc(beside, func(q besideRead) bool { return q.sees(p) }) {
		fl.besideError(w, p)
		return
	}
	if name := fl.copiesAbove(p, w); name != "" {
		c.seen[pos] = true
		t.unsupportedShared(w.n, "a copy of "+name+" to elements below it: in Go a node then reaches itself, and the model copies the nodes (use a new slice)", RuleHeap)
		return
	}
	if name := fl.keptBeside(p, w); name != "" {
		c.seen[pos] = true
		t.unsupportedShared(w.n, "a write to memory of "+name+", which the same statement stores in another target: in Go that target sees the write, and the model stores the value from before it (use two statements)", RuleHeap)
		return
	}
	for _, r := range s.sortedOf(p.v) {
		for _, r := range []sharePair{r, r.flip()} {
			if r.a.v != p.v || !comparablePaths(r.a.path, p.path) {
				continue
			}
			// The write reaches the memory past a, not only a itself.
			if n := refSteps(r.a.path); n > w.level || n == w.level && !r.cell {
				continue
			}
			if w.appends && !r.bLong {
				continue // only a longer slice sees an append
			}
			if fl.t.moveOf(fl.body).onlyRead(r.a, fl.inout) {
				continue // no code writes the memory of this field
			}
			if fl.viaReads(r, p) {
				continue // the write of b.off does not write the elements of b.in
			}
			u := r.b.v
			switch g, ghost := fl.ghostOf[u]; {
			case ghost && fl.inout[fl.params[g]]:
				// The memory of the parameter that the caller gets back.
				continue
			case ghost && fl.params[g] == p.v && !w.appends && !w.call:
				// The other checks have the writes of a parameter that the
				// caller does not get back. They do not have p.a =
				// append(p.a, v) after a cut of p.a, which writes an element
				// that the caller has (issue #980).
				continue
			case slices.ContainsFunc(beside, func(q besideRead) bool { return q.sees(r.b) }):
				fl.besideError(w, r.b)
				return
			case ghost, later, isGlobalVar(u):
			case fl.inout[u]:
				// The caller gets it back.
			case isCall && in(w.at, call) && fl.callHas(w.at, call, u):
				// The call can read it.
			case u.Pos() == token.NoPos:
				if !fl.laterPass(r, p) {
					continue
				}
				// A call that writes only fields, as p.a = v, writes no element of the slice or the
				// map of the loop, unless an element holds the struct or the loop goes over an
				// array of it. checkRanges has this rule too.
				if over := u.Type(); (!w.elem || w.array && !fl.inArray(r.a)) && noPointers(over) && !t.inElem(w.e, over) && (isPlaceWrite(w) || !holdsTarget(over, t.typeOf(w.e))) {
					continue
				}
				// An append of a called function writes past the length of its slice, and the
				// loop reads elements before it, unless a slice was cut, as in checkRanges.
				if w.call && w.appends && fl.overLoop[u].place && !t.bodyShrinks(fl.body) {
					continue
				}
			case fl.storesAbove(w, r):
				// a.next = b, and b.next is a: a cycle, also if nothing uses b later.
			case !f.liveAfter(u, w.at):
				continue
			}
			c.seen[pos] = true
			name := fl.name(r.b)
			if g, ghost := fl.ghostOf[u]; ghost && fl.params[g] == p.v {
				name = "the " + name + " of the caller"
			}
			t.unsupportedShared(w.n, pairWrite+", "+name+": "+pairWhy, RuleHeap)
			return
		}
	}
}

// storesAbove tells if the statement of the write w assigns a value through which Go can reach
// the place r.b: the value is a copy of it, or of a place above it. r.b holds the memory that
// the assignment writes, so the memory then holds itself, and no variable has to be read later
// for Go to see it (issue #1877). A value below r.b (a.next = b.next.next, where b.next is a)
// is a part of that memory, and the store takes out what is between. If the pair is not exact,
// the place can be anywhere below r.b, so such a value counts too.
//
// Each value of the statement counts, and not only the one that goes to the target of w: a
// cycle can go over two targets (a.next, c.next = c, b, where b.next is a).
func (fl *pairFlow) storesAbove(w writeAt, r sharePair) bool {
	as, ok := w.at.(*ast.AssignStmt)
	if !ok {
		return false
	}
	p := r.b
	for _, x := range as.Rhs {
		for _, l := range fl.value(x).leaves {
			if l.src.v == p.v && (len(l.src.path) <= len(p.path) || !r.exact) && comparablePaths(l.src.path, p.path) {
				return true
			}
		}
	}
	return false
}

// copiesAbove gives the name of a place at or above p that the write w copies to the elements of
// p: copy(a.kids[0].kids, a.kids). The node a.kids[0] then is its own child, as with an assignment
// (storesAbove). "" is none. Both places are in one variable, so there is no pair of them.
func (fl *pairFlow) copiesAbove(p sharePlace, w writeAt) string {
	name := ""
	inspectHead(w.at, func(n ast.Node) {
		c, ok := n.(*ast.CallExpr)
		if !ok || name != "" || !isBuiltinCall(fl.t.info, c, "copy") || c.Args[0] != w.n {
			return
		}
		for _, l := range fl.value(c.Args[1]).leaves {
			// A reference in an element (copy(a.kids, []V{a})) can also be to the memory of p itself.
			// The slice that copy reads can have it: copy(a.kids, a.kids[1:]) moves the elements.
			n, in := refSteps(l.src.path), refSteps(l.dst) > 0
			if l.src.v == p.v && (n < refSteps(p.path) || in && n == refSteps(p.path)) && comparablePaths(l.src.path, p.path) {
				name = fl.name(l.src)
			}
		}
	})
	return name
}

// checkAppendSelf rejects an append to a field of a struct of the struct itself: v.sub =
// append(v.sub, v), for type V struct{ sub []V; … }. The compiler of Go 1.24 to 1.27 writes v.sub
// before it copies v to the new element, if it optimizes, so the program does not do what the
// specification says, and what the model has.
func (fl *pairFlow) checkAppendSelf() {
	t := fl.t
	ast.Inspect(fl.body, func(n ast.Node) bool {
		if _, ok := n.(*ast.FuncLit); ok {
			return false // checked on its own
		}
		c, ok := n.(*ast.CallExpr)
		if !ok || !t.isBuiltinAppend(c) || c.Ellipsis.IsValid() {
			return true
		}
		p, ok := fl.writePlace(c.Args[0])
		if !ok {
			return true
		}
		for _, a := range c.Args[1:] {
			if _, ok := t.typeOf(a).Underlying().(*types.Struct); !ok {
				continue
			}
			q, ok := fl.place(a)
			pos := t.fset.Position(a.Pos())
			if ok && q.v == p.v && len(q.path) < len(p.path) && comparablePaths(q.path, p.path) && !fl.check.seen[pos] {
				fl.check.seen[pos] = true
				t.unsupportedFix(a, "an append to a field of a struct of the struct itself",
					"an append to "+fl.name(p)+" of "+fl.name(q)+", which has that field: the Go compiler can change the field before it copies the struct, so the program does not do what the Go specification says",
					"Copy the struct to a new variable first: t := v; v.sub = append(v.sub, t).")
			}
		}
		return true
	})
}

// keptBeside gives the name of a value that the statement of the write w stores in another
// target, and that holds the memory that w writes at the place p: a.next, c.k = c, 9, or
// a.next, c.k = f(c), where a call gives both values. In Go the
// target sees the write. The model stores the value from before it (issue #1887). A value
// with w in it does not count, as in s, n = append(s, v), 1: the other checks have it. "" is
// none.
func (fl *pairFlow) keptBeside(p sharePlace, w writeAt) string {
	as, ok := w.at.(*ast.AssignStmt)
	if !ok || len(as.Lhs) < 2 {
		return ""
	}
	for _, x := range as.Rhs {
		if in(x, w.n) {
			continue
		}
		for _, l := range fl.value(x).leaves {
			if l.src.v != p.v || !comparablePaths(l.src.path, p.path) {
				continue
			}
			if n := refSteps(l.src.path); n < w.level || n == w.level && l.cell {
				return fl.name(l.src)
			}
		}
	}
	return ""
}

func (fl *pairFlow) besideError(w writeAt, p sharePlace) {
	fl.check.seen[fl.t.fset.Position(w.n.Pos())] = true
	fl.t.unsupportedShared(w.n, "an append that writes the elements of "+fl.name(p)+", in a statement that also uses "+fl.name(p)+" out of the append: Go can read them after the write, and the model reads them before it (use two statements)", RuleHeap)
}

// besideRead is a place that a statement reads next to an append. header: only the
// length or the capacity of the slice there.
type besideRead struct {
	sharePlace
	header bool
}

// sees tells if the read can give an element of the slice at p. The header of the
// slice at p is no element of it, but that of p[0] is.
func (q besideRead) sees(p sharePlace) bool {
	return q.v == p.v && comparablePaths(q.path, p.path) && (!q.header || len(q.path) > len(p.path))
}

// readsBeside gives the places that the statement of w reads out of w, if w is an
// append: Go reads the arguments of the append before it writes, but the rest of the
// statement can run after it, also on its left, because Go orders calls only (issue
// #982). A function literal counts with all that it reads. A call on the left has run before, and what it read does not count if its
// result holds no memory.
func (fl *pairFlow) readsBeside(w writeAt) []besideRead {
	c, ok := w.n.(*ast.CallExpr)
	if !ok || !fl.t.isBuiltinAppend(c) && !fl.t.isStdAppend(c) {
		return nil
	}
	var out []besideRead
	lits := 0 // the function literals around n, which can run after the append
	var visit func(n ast.Node) bool
	indexes := func(x ast.Expr) { // the indexes of a place are reads of their own
		ast.Inspect(x, func(m ast.Node) bool {
			if i, ok := m.(*ast.IndexExpr); ok {
				ast.Inspect(i.Index, visit)
			}
			return true
		})
	}
	visit = func(n ast.Node) bool {
		switch x := n.(type) {
		case nil:
			return false
		case *ast.BlockStmt:
			if lits == 0 {
				return false
			}
		case *ast.FuncLit:
			lits++
			ast.Inspect(x.Body, visit)
			lits--
			return false
		case *ast.AssignStmt:
			// A target is no read. The one that gets the append, r[i] =
			// append(r[i][:0], v), can have its memory. But a write to another
			// element comes after the append.
			for i, l := range x.Lhs {
				p, ok := fl.place(l)
				if !ok {
					ast.Inspect(l, visit)
					continue
				}
				indexes(l)
				if refSteps(p.path) > 0 && !(len(x.Lhs) == len(x.Rhs) && ast.Unparen(x.Rhs[i]) == ast.Expr(c)) {
					out = append(out, besideRead{p, false})
				}
			}
			for _, r := range x.Rhs {
				ast.Inspect(r, visit)
			}
			return false
		case *ast.CallExpr:
			if x == c {
				return false
			}
			if isBuiltinCall(fl.t.info, x, "len") || isBuiltinCall(fl.t.info, x, "cap") {
				if p, ok := fl.place(x.Args[0]); ok {
					out = append(out, besideRead{p, true})
					indexes(x.Args[0])
					return false
				}
				return true
			}
			if tv := fl.t.info.Types[x.Fun]; lits == 0 && !tv.IsType() && !tv.IsBuiltin() && x.End() <= c.Pos() && !fl.resultHolds(x) {
				return false
			}
		case ast.Expr:
			if p, ok := fl.place(x); ok {
				out = append(out, besideRead{p, false})
				indexes(x)
				return false
			}
		}
		return true
	}
	ast.Inspect(w.at, visit)
	return out
}

// resultHolds tells if a result of the call c can hold memory.
func (fl *pairFlow) resultHolds(c *ast.CallExpr) bool {
	ty := fl.t.typeOf(c)
	if tuple, ok := ty.(*types.Tuple); ok {
		for v := range tuple.Variables() {
			if fl.holds(v.Type()) {
				return true
			}
		}
		return false
	}
	return ty != nil && fl.holds(ty)
}

// laterPass tells whether a later pass of a range loop can read what a write of the place p
// writes, where r is a pair of a place that p is in, or that is in p, and a place in the value
// that the loop goes over. The loop holds that value until it ends, also if nothing else has a
// name for it (issues #966 and #2027). It does not read the element of this pass or of an earlier
// one again. checkRanges has the writes that name the place of the loop.
func (fl *pairFlow) laterPass(r sharePair, p sharePlace) bool {
	lp, ok := fl.overLoop[r.b.v]
	if !ok || lp.live != nil && lp.live == p.v {
		return false
	}
	path := r.b.path
	if r.exact && len(p.path) > len(r.a.path) {
		path = slices.Concat(path, p.path[len(r.a.path):])
	}
	for _, s := range path {
		if isIndexStep(s) {
			k := s[2 : len(s)-1]
			return k != "@"+strconv.Itoa(lp.n) && k != "<"+strconv.Itoa(lp.n)
		}
	}
	return true
}

// inArray tells whether p is an array, or in one.
func (fl *pairFlow) inArray(p sharePlace) bool {
	for i := range len(p.path) + 1 {
		ty := fl.typeAt(sharePlace{v: p.v, path: p.path[:i]})
		if ty == nil {
			return true // not known
		}
		if _, ok := ty.Underlying().(*types.Array); ok {
			return true
		}
	}
	return false
}

// holdsTarget tells if a value of type ty can have in it what a call writes through an argument of
// type arg, a struct or a pointer to one.
func holdsTarget(ty, arg types.Type) (found bool) {
	if arg == nil {
		return true
	}
	if p, ok := arg.Underlying().(*types.Pointer); ok {
		arg = p.Elem()
	}
	typesIn(ty, func(in types.Type) { found = found || types.Identical(in, arg) })
	return found
}

// isPlaceWrite: the write is that of the assignment, and not of a call in it, as
// f in n = f(a).
func isPlaceWrite(w writeAt) bool {
	switch at := w.at.(type) {
	case *ast.AssignStmt:
		return slices.Contains(at.Lhs, w.e)
	case *ast.IncDecStmt:
		return w.e == at.X
	}
	return false
}

// callHas tells whether the call in the statement at that writes its argument (or
// receiver) w can read the memory of v: at uses v, other than in an argument of
// that call whose type holds no memory. Go evaluates such an argument, b.n in
// set(a, b.n), before the call.
func (fl *pairFlow) callHas(at ast.Node, w ast.Expr, v *types.Var) bool {
	t := fl.t
	found := false
	ast.Inspect(at, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok && slices.ContainsFunc(t.inoutArgs(c), func(a ast.Expr) bool { return a == w }) {
			found = found || usesVar(t, c.Fun, v)
			for _, a := range c.Args {
				found = found || mayHold(t.typeOf(a)) && usesVar(t, a, v)
			}
			return false
		}
		if id, ok := n.(*ast.Ident); ok && t.info.Uses[id] == v {
			found = true
		}
		return !found
	})
	return found
}

func usesVar(t *translator, n ast.Node, v *types.Var) bool {
	found := false
	ast.Inspect(n, func(m ast.Node) bool {
		if id, ok := m.(*ast.Ident); ok && t.info.Uses[id] == v {
			found = true
		}
		return !found
	})
	return found
}

// name gives a place as text, for an error.
func (fl *pairFlow) name(p sharePlace) string {
	var b strings.Builder
	b.WriteString(p.v.Name())
	for _, s := range p.path {
		switch {
		case s == "*":
		case isIndexStep(s):
			b.WriteString("[…]")
		default:
			b.WriteString(s)
		}
	}
	return b.String()
}

// checkGlobals rejects an assignment that gives a variable of the package
// memory with another name.
func (fl *pairFlow) checkGlobals(s shareState, dests map[int]pairDest, at ast.Node) {
	c := fl.check
	if c == nil || fl.quiet > 0 || s == nil {
		return
	}
	pos := fl.t.fset.Position(at.Pos())
	for _, i := range slices.Sorted(maps.Keys(dests)) {
		d := dests[i]
		if !isGlobalVar(d.at.v) || c.seen[pos] || isIOReader(fl.typeAt(d.at)) {
			continue // the model of an io.Reader has no memory (checkReaderState)
		}
		for _, r := range s.sortedOf(d.at.v) {
			for _, r := range []sharePair{r, r.flip()} {
				if r.a.v != d.at.v || !comparablePaths(r.a.path, d.at.path) {
					continue
				}
				u := r.b.v
				if _, ghost := fl.ghostOf[u]; !ghost && !isGlobalVar(u) && !fl.inout[u] && !c.f.liveAfter(u, at) {
					continue
				}
				if c.seen[pos] {
					continue
				}
				c.seen[pos] = true
				fl.t.unsupportedShared(at, "a variable of the package gets memory that has a second name, "+fl.name(r.b)+": in Go a write through one name is seen through the other, and the model has two copies (store a new value)", RuleHeap)
			}
		}
	}
}

// checkLeave rejects a parameter that the caller gets back with memory that
// has a second name.
func (fl *pairFlow) checkLeave(s shareState, at ast.Node) {
	c := fl.check
	if c == nil || fl.quiet > 0 {
		return
	}
	pos := fl.t.fset.Position(at.Pos())
	if _, end := at.(*ast.BlockStmt); end && !c.lit {
		at = c.f.fd.Name // a literal can be outside all functions, with no fd
		pos = fl.t.fset.Position(at.Pos())
	}
	for _, r := range s.sorted() {
		for _, r := range []sharePair{r, r.flip()} {
			if !fl.inout[r.a.v] || c.seen[pos] {
				continue
			}
			u := r.b.v
			g, ghost := fl.ghostOf[u]
			if ghost && fl.params[g] == fl.paramOf(r.a.v) || fl.paramOf(u) == fl.paramOf(r.a.v) && u != r.a.v {
				continue // its own memory
			}
			if !ghost && !fl.inout[u] && !isGlobalVar(u) {
				continue
			}
			if fl.t.sentinels[u] || fl.t.aliases[u] != "" || stdSentinelKey(u) != "" {
				continue // the error of an errors.New, or io.EOF, which nothing can write
			}
			if !isGlobalVar(u) && (fl.onlyParam(r) || fl.isFunc(r.a) || fl.isFunc(r.b)) {
				continue // only for some types T, or the variables that a function value reads: the caller checks its writes (stores)
			}
			if ghost && !fl.inout[fl.params[g]] && fl.viaReads(r, r.a) {
				// The function writes neither the memory nor its name: the caller
				// has the pair (stores).
				why := c.readLeave()
				if why == "" {
					continue
				}
				c.seen[pos] = true
				fl.t.unsupportedShared(at, why+" that puts the memory of "+fl.name(r.b)+" in the //lean:reads field of "+fl.name(r.a)+": its callers can be code that go2lean does not see", RuleSummary)
				continue
			}
			if ghost && !fl.inout[fl.params[g]] && !fl.t.hasSystem && c.readLeave() == "" {
				continue // the function only reads it, and the caller has the pair (stores)
			}
			c.seen[pos] = true
			fl.t.unsupportedShared(at, "the parameter "+fl.name(r.a)+", which the caller gets back, holds memory that has a second name, "+fl.name(r.b)+": in Go a write through one name is seen through the other, and the model gives the caller two copies (store a new value)", RuleHeap)
		}
	}
}

func (fl *pairFlow) isFunc(p sharePlace) bool {
	ty := fl.typeAt(p)
	if ty == nil {
		return false
	}
	_, ok := ty.Underlying().(*types.Signature)
	return ok
}

// onlyParam tells whether the memory of the pair r is in values whose type is
// a type parameter.
func (fl *pairFlow) onlyParam(r sharePair) bool {
	return r.param || !r.cell && !fl.holdsNow(r.a) && !fl.holdsNow(r.b)
}

// holdsNow tells whether the value at p holds memory for each type that a
// type parameter can stand for.
func (fl *pairFlow) holdsNow(p sharePlace) bool {
	ty := fl.typeAt(p)
	if ty == nil {
		return true
	}
	_, param := types.Unalias(ty).(*types.TypeParam)
	return !param && fl.holds(ty)
}

// checkFuncPairs rejects a function whose results share memory with each
// other where the caller does not know the function: a function literal, a
// function or a method used as a value, and a method that an interface can
// call.
func (f *funcCtx) checkFuncPairs(fl *pairFlow, fn *types.Func, c *pairCheck) {
	t := f.t
	const what = " whose results share memory with each other: the caller cannot know it, and the model gives it two copies (return a copy of the memory)"
	reject := func(at ast.Node, s string) {
		if pos := t.fset.Position(at.Pos()); !c.seen[pos] {
			c.seen[pos] = true
			t.unsupportedShared(at, s+what, RuleSummary)
		}
	}
	if c.lit {
		if _, _, ok := selfShares(fl.sum); ok {
			reject(fl.body, "a function literal")
		}
		return
	}
	calls := map[ast.Expr]bool{}
	use := func(id *ast.Ident) {
		g, ok := t.info.Uses[id].(*types.Func)
		if !ok || calls[id] || g.Pkg() == nil {
			return
		}
		if sum, ok := t.shareSumOf(g); ok {
			if _, _, ok := selfShares(sum); ok {
				reject(id, "the function value "+id.Name)
			}
		}
	}
	scan := func(n ast.Node) {
		ast.Inspect(n, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				fun := ast.Unparen(n.Fun)
				switch x := fun.(type) {
				case *ast.IndexExpr:
					fun = ast.Unparen(x.X)
				case *ast.IndexListExpr:
					fun = ast.Unparen(x.X)
				}
				calls[fun] = true
				if sel, ok := fun.(*ast.SelectorExpr); ok {
					calls[sel.Sel] = true
				}
			case *ast.Ident:
				use(n)
			}
			return true
		})
	}
	scan(f.fd.Body)
	if fn == nil {
		return
	}
	// shareSumOf computes the summaries if no function before this one did: the
	// order of the declarations does not change what is refused (issue #1020).
	if sum, _ := t.shareSumOf(fn); sum == nil {
		return
	} else if _, _, ok := selfShares(sum); !ok {
		return
	}
	if t.calledByInterface(fn) {
		reject(f.fd.Name, "a method that an interface can call,")
	}
	// A function value in the declaration of a variable of the package.
	for _, file := range t.files {
		for _, d := range file.Decls {
			if gd, ok := d.(*ast.GenDecl); ok {
				ast.Inspect(gd, func(n ast.Node) bool {
					if call, ok := n.(*ast.CallExpr); ok {
						calls[ast.Unparen(call.Fun)] = true
					}
					if id, ok := n.(*ast.Ident); ok && !calls[id] && t.info.Uses[id] == fn {
						reject(f.fd.Name, "a function used as a value,")
					}
					return true
				})
			}
		}
	}
}

// calledByInterface tells whether a call through an interface can run the method fn, in the
// model. An interface of the program has a model in its own package, and a value of it is nil or
// a struct of that package that implements it (implsOf), not a pointer to one. So such a call
// runs a method with a pointer receiver only if the struct embeds the pointer, and none of a
// struct of another package. An interface of
// the standard library, or one with no name, has no model. For these the name decides: what the
// library does with a value is not known. So it does for a generic interface.
func (t *translator) calledByInterface(fn *types.Func) bool {
	if fn.Signature().Recv() == nil {
		return false
	}
	if t.ifaceOthers == nil {
		t.ifaceOthers = map[string]bool{}
		declared := map[ast.Expr]bool{} // interface{ … } in type I interface{ … }
		for _, f := range t.files {
			ast.Inspect(f, func(n ast.Node) bool {
				if ts, ok := n.(*ast.TypeSpec); ok && !ts.Assign.IsValid() && ts.TypeParams == nil {
					declared[ts.Type] = true
				}
				return true
			})
		}
		for e, tv := range t.info.Types {
			if !tv.IsType() || tv.Type == nil || declared[e] {
				continue
			}
			it, ok := tv.Type.Underlying().(*types.Interface)
			if n, named := types.Unalias(tv.Type).(*types.Named); !ok || named && n.Obj().Pkg() != nil && (n.Obj().Pkg() == t.pkg || t.isDep(n.Obj().Pkg())) {
				continue
			}
			for m := range it.Methods() {
				t.ifaceOthers[m.Name()] = true
			}
		}
	}
	if t.ifaceOthers[fn.Name()] {
		return true
	}
	for _, o := range t.info.Defs { // also the types in a function
		tn, ok := o.(*types.TypeName)
		if !ok {
			continue
		}
		it, ok := tn.Type().Underlying().(*types.Interface)
		if _, param := tn.Type().(*types.TypeParam); !ok || param {
			continue
		}
		for m := range it.Methods() {
			if m.Name() != fn.Name() {
				continue
			}
			for _, im := range t.implsOf(tn) {
				// The method can come from an embedded field, also one with a pointer.
				if g, _, _ := types.LookupFieldOrMethod(im.Type(), false, t.pkg, m.Name()); g == fn.Origin() {
					return true
				}
			}
		}
	}
	return false
}

// interfaceMethod tells whether an interface that the package can see has a
// method with this name.
func (t *translator) interfaceMethod(name string) bool {
	if t.ifaceNames == nil {
		t.ifaceNames = map[string]bool{}
		add := func(ty types.Type) {
			if it, ok := ty.Underlying().(*types.Interface); ok {
				for i := 0; i < it.NumMethods(); i++ {
					t.ifaceNames[it.Method(i).Name()] = true
				}
			}
		}
		for _, tv := range t.info.Types {
			if tv.IsType() && tv.Type != nil {
				add(tv.Type)
			}
		}
		for _, p := range append([]*types.Package{t.pkg}, t.programImports()...) {
			for _, n := range p.Scope().Names() {
				if tn, ok := p.Scope().Lookup(n).(*types.TypeName); ok {
					add(tn.Type())
				}
			}
		}
	}
	return t.ifaceNames[name]
}
