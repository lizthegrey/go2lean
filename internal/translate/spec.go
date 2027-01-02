package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// A contract expression is a Go expression with these differences:
//
//   - Integer arithmetic is on mathematical integers: there is no overflow.
//     An int64 variable x is x.toInt in Lean.
//   - Go / and % truncate toward zero, so they are Int.tdiv and Int.tmod.
//   - In //lean:ensures, result is the result of the function. If the
//     function has more than one, they are result0, result1, …. A named result
//     has its name, unless that is _.
//   - == on two conditions is "if and only if".
//
//   - forall i, j int :: e and exists i int :: e quantify over mathematical
//     integers. A quantifier extends to the end of its parentheses.
//   - a ==> b is "a implies b". It has the lowest precedence.
//   - old(e) is the value of e at the call. In //lean:ensures, a slice
//     parameter that the function writes is its final value.
//   - len(a), a[i] and perm(a, b) (a and b have the same elements) are
//     permitted on slices.
//   - p == nil and p != nil on pointers; p.f and *p read the value, or the
//     zero value if p is nil. length(p) is the number of nodes in a chain
//     of a struct type with one field that points to the same type.
//
// Contracts cannot call other functions.

type directive struct {
	kind string // requires, ensures, on_panic, invariant, decreases
	text string
	pos  token.Pos
}

// cutDirective gives the kind and the text of a //lean:kind comment. The text
// can be a reason that go2lean does not read (//lean:trusted the reason), so
// each place that looks for a directive must use this one rule (issue #890).
func cutDirective(c *ast.Comment) (kind, text string, ok bool) {
	rest, ok := strings.CutPrefix(c.Text, "//lean:")
	kind, text, _ = strings.Cut(rest, " ")
	return kind, text, ok
}

// directives reads the //lean: lines of a comment group.
func (t *translator) directives(g *ast.CommentGroup) []directive {
	if g == nil {
		return nil
	}
	var out []directive
	for _, c := range g.List {
		kind, text, ok := cutDirective(c)
		if !ok {
			continue
		}
		t.used[g] = true
		// The expression starts after "//lean:kind ".
		pos := c.Pos() + token.Pos(len("//lean:")+len(kind)+1)
		out = append(out, directive{kind: kind, text: strings.TrimSpace(text), pos: pos})
	}
	return out
}

// contracts reads the //lean:requires and //lean:ensures lines of the
// function's doc comment, and translates them.
func (f *funcCtx) contracts() (requires, ensures []string) {
	t := f.t
	scope := t.info.Scopes[f.fd.Type]

	// The names of the results in contracts.
	res := f.sig.Results()
	resObjs := map[types.Object]string{}
	for i := 0; i < res.Len(); i++ {
		r := res.At(i)
		if r.Name() != "" {
			n := f.declare(r, r.Name(), i)
			f.results = append(f.results, r)
			f.resultNames = append(f.resultNames, n)
			if r.Name() != "_" {
				resObjs[r] = n
				continue
			}
		}
		name := "result"
		if res.Len() > 1 {
			name = fmt.Sprintf("result%d", i)
		}
		if r.Name() == "" {
			f.resultNames = append(f.resultNames, f.declare(nil, name, i))
		}
		if o := scope.Lookup(name); o != nil {
			// A parameter or a named result has this name; contracts cannot name
			// the result. One with no position is ours, from the instance before
			// this one (monoInstances): its type is the one in the signature.
			if !o.Pos().IsValid() {
				resObjs[o] = f.resultNames[i]
			}
			continue
		}
		v := types.NewVar(token.NoPos, t.pkg, name, r.Type())
		scope.Insert(v)
		resObjs[v] = f.resultNames[i]
		if t.embedLow != nil {
			nameResult(t.embedLow.pkg, t.embedLow.info, f.fd, name, i)
		}
		if t.inner != nil {
			nameResult(t.inner.pkg, t.inner.info, f.fd, name, i)
		}
	}

	for _, d := range t.directives(f.fd.Doc) {
		switch d.kind {
		case "requires", "ensures":
			s := f.specExpr(d, f.fd.Body.Lbrace, resObjs, false)
			if d.kind == "requires" {
				requires = append(requires, s)
			} else {
				ensures = append(ensures, s)
			}
		case "decreases":
			f.measure(d)
		case "invariant":
			// loopContracts reads it.
			loop := false
			ast.Inspect(f.fd.Body, func(n ast.Node) bool {
				switch n.(type) {
				case *ast.ForStmt, *ast.RangeStmt: // also a loop that lowerJumps makes for labels
					loop = true
				}
				return !loop
			})
			if !loop {
				t.errorf(d.pos, "//lean:invariant on a function is for each of its loops, and %s has none", f.fd.Name.Name)
			}
		case "trusted":
			f.trusted = true
		case "slice":
			// lowerElems reads it (asm.go).
		case "reads":
			// lowerAsm reads it (asm.go).
		case "same_pointers":
			// samePointers reads it (asm.go).
			if !docHas(f.fd.Doc, "//lean:trusted") || d.text != "" || !t.callsAsm(f.fd) {
				t.errorf(d.pos, "//lean:same_pointers has no arguments, and is permitted only on a //lean:trusted function that calls assembly")
			}
		case "may_panic":
			f.mayPanic = true
		case "on_panic":
			f.onPanic = append(f.onPanic, f.specExpr(d, f.fd.Body.Lbrace, resObjs, false))
		case "may_block":
			f.mayBlock = true
		case "weak":
			// The contract says little on purpose (issue #186): go2lean
			// mutate does not test it. The model does not change.
			if d.text == "" {
				t.errorf(d.pos, "//lean:weak needs a reason: say why the contract says no more, as //lean:weak only the absence of a panic matters")
			}
		case "terminates":
			t.errorf(d.pos, "//lean:terminates is permitted only on a //lean:system function")
		case "always":
			t.errorf(d.pos, "//lean:always is permitted only on a //lean:system function")
		default:
			t.errorf(d.pos, "//lean:%s is not permitted on a function; use requires, ensures, invariant, decreases, trusted, may_panic, on_panic, may_block or weak", d.kind)
		}
	}
	if f.mayPanic && len(f.onPanic) > 0 {
		t.errorf(f.fd.Pos(), "//lean:may_panic and //lean:on_panic on one function: //lean:on_panic permits a panic too, and says what is true then")
	}
	// A captured variable that a lifted function literal gets by its address
	// (closurelift.go) is never nil: each call shows it. The user cannot say so,
	// because the variable is not a pointer in the code. A caller gets the
	// pointer back, and gives it to the next call.
	for _, p := range f.liftedPtrs() {
		requires = append(requires, f.paramNames[p]+" ≠ none")
		if final := f.paramNames[p] + "'"; slices.Contains(f.finalNames, final) {
			ensures = append(ensures, final+" ≠ none")
		}
	}

	return requires, ensures
}

// liftedPtrs gives the parameters of a lifted function literal that are the
// addresses of captured variables.
func (f *funcCtx) liftedPtrs() []*types.Var {
	if f.fd == nil || f.fd.Recv != nil {
		return nil
	}
	l := f.t.lifted[f.fd.Name.Name]
	if l == nil {
		return nil
	}
	var out []*types.Var
	for _, p := range allParams(f.sig)[:len(l.ptrs)+l.vals] {
		if slices.Contains(l.ptrs, p.Name()) {
			out = append(out, p)
		}
	}
	return out
}

// sliceNil translates s == nil, or s != nil if not, for a slice in a contract
// (slicenil.go).
func (c *specCtx) sliceNil(e ast.Expr, not bool) specVal {
	t := c.f.t
	var to any
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		if v, ok := c.info.Uses[id].(*types.Var); ok {
			to = v
			if name, isRes := c.res[v]; isRes {
				if i := slices.Index(c.f.resultNames, name); i >= 0 {
					to = nilResult{t.funcObj(c.f.fd), i}
				}
			}
		}
	}
	ifEmpty, never := to != nil && t.nilKnown(to, nilIfEmpty), to != nil && t.nilKnown(to, notNil)
	op := " = 0)"
	if not {
		op = " ≠ 0)"
	}
	switch {
	case ifEmpty:
		return specVal{s: "((" + atom(c.expr(e).s) + ".size : Int)" + op, kind: kProp}
	case never && not:
		return specVal{s: "True", kind: kProp}
	case never:
		return specVal{s: "False", kind: kProp}
	}
	c.errorf("%s", sliceNilReason)
	return specVal{s: "True", kind: kProp}
}

// loopContracts reads the //lean:invariant and //lean:decreases lines
// directly before a for loop, after the //lean:invariant lines of the
// function's doc comment, which are for each of its loops, also for one that
// a label makes. dec is "" for a loop with no measure, if optionalDec is true
// or the loop can have an unknown bound (mayblock.go).
func (f *funcCtx) loopContracts(s ast.Node, pos token.Pos, optionalDec bool) (invs []string, dec string) {
	t := f.t
	f.curLoop = s
	defer func() { f.curLoop = nil }()
	// A literal of a package-level variable has no function around it. init has no
	// contract: checkUnusedDirectives reports its lines.
	if f.fd != nil && (f.fd.Recv != nil || f.fd.Name.Name != "init") {
		for _, d := range t.directives(f.fd.Doc) {
			if d.kind == "invariant" {
				invs = append(invs, f.specExpr(d, pos, nil, false))
			}
		}
	}
	// The loop can set the variable that has the pointer, from the result of a
	// call (see contracts).
	for _, p := range f.liftedPtrs() {
		if n := f.names[p]; n != "" && n != f.paramNames[p] {
			invs = append(invs, n+" ≠ none")
		}
	}
	g := t.commentBefore(t.loopLabel(s))
	for _, d := range t.directives(g) {
		switch d.kind {
		case "invariant":
			invs = append(invs, f.specExpr(d, pos, nil, false))
		case "decreases":
			if dec != "" {
				t.errorf(d.pos, "a loop can have only one //lean:decreases")
			}
			dec = f.specExpr(d, pos, nil, true)
		default:
			t.errorf(d.pos, "//lean:%s is not permitted on a loop; use invariant or decreases", d.kind)
		}
	}
	if dec == "" && !optionalDec && !f.mayBlock {
		if text, abs := t.defaultMeasure(s); text != "" {
			// A bound that a contract cannot read needs the line of the user.
			before := len(t.errs)
			d := f.specExpr(directive{kind: "decreases", text: text, pos: s.Pos()}, pos, nil, true)
			if abs {
				d = strings.TrimSuffix(d, ".toNat") + ".natAbs"
			}
			if len(t.errs) == before {
				dec = d
				f.line(f.loopInd, "-- go2lean supplies the measure of this loop. A //lean:decreases line before it replaces the measure.")
			}
			t.errs = t.errs[:before]
		}
	}
	if fs, ok := s.(*ast.ForStmt); ok {
		if m, ok := t.innerMoves[fs]; ok {
			invs = append(invs, f.innerInvariant(m, pos)...)
		}
	}
	_, label := s.(*ast.LabeledStmt)
	// A function literal has a context of its own, with no directive.
	if dec == "" && !optionalDec && (label || !f.mayBlock) {
		what := "a for loop"
		if label {
			what = "a label that the code jumps back to, and each label after it in its block,"
		}
		t.errorf(s.Pos(), "%s needs a //lean:decreases comment, so that the proof shows that it terminates", what)
		dec = "0"
	}
	return invs, dec
}

// commentBefore finds the comment group that ends on the line before n. The
// copies of a function (closurearg.go) have the lines of the function, so it is
// the last one before n in the text.
func (t *translator) commentBefore(n ast.Node) *ast.CommentGroup {
	for _, file := range t.files {
		if t.fset.File(file.Pos()) != t.fset.File(n.Pos()) {
			continue
		}
		var last *ast.CommentGroup
		for _, g := range file.Comments {
			if g.End() <= n.Pos() && directlyBefore(t.fset, g.End(), n.Pos()) {
				last = g
			}
		}
		if last != nil {
			return last
		}
	}
	return nil
}

// specExpr parses, type-checks and translates one contract expression.
// If measure is true, the expression is an integer termination measure and
// the result is a Nat; else it is a condition and the result is a Prop.
func (f *funcCtx) specExpr(d directive, scopePos token.Pos, resObjs map[types.Object]string, measure bool) string {
	t := f.t
	text, err := rewriteContract(d.text)
	if err != nil {
		return t.errorf(d.pos, "//lean:%s: %v", d.kind, err)
	}
	e, err := parser.ParseExpr(text)
	if err != nil {
		msg := err.Error()
		if el, ok := err.(scanner.ErrorList); ok && len(el) > 0 {
			msg = el[0].Msg
		}
		return t.errorf(d.pos, "//lean:%s: %s", d.kind, msg)
	}
	info := &types.Info{
		Types:      map[ast.Expr]types.TypeAndValue{},
		Uses:       map[*ast.Ident]types.Object{},
		Defs:       map[*ast.Ident]types.Object{},
		Scopes:     map[ast.Node]*types.Scope{},
		Selections: map[*ast.SelectorExpr]*types.Selection{},
	}
	if name := t.copies.otherName(t.pkg, e, scopePos); name != "" {
		return t.errorf(d.pos, "//lean:%s: the name %s means something else with the copy of the nodes of another package (issue #1892)", d.kind, name)
	}
	e, innerErr := t.inner.contract(t.fset, e, scopePos)
	// The promoted fields of the source, as in the code (embed.go).
	pkg, promoted := t.pkg, &types.Info{Selections: map[*ast.SelectorExpr]*types.Selection{}, Uses: map[*ast.Ident]types.Object{}}
	if t.embedLow != nil {
		pkg = t.embedLow.pkg
	}
	if types.CheckExpr(t.fset, pkg, scopePos, e, promoted) == nil {
		namePromoted(pkg, promoted, e, t.embedLow.named())
	}
	if err := types.CheckExpr(t.fset, t.pkg, scopePos, e, info); err != nil {
		msg := err.Error()
		if te, ok := err.(types.Error); ok {
			msg = te.Msg
		}
		return t.errorf(d.pos, "//lean:%s: %s", d.kind, msg)
	}
	if innerErr != nil && t.inner.uses(info) {
		return t.errorf(d.pos, "//lean:%s: %v", d.kind, innerErr)
	}
	if x, n := t.exprNode(e, info); n != nil {
		return t.errorf(d.pos, "//lean:%s: %s has a node of the //lean:heap type %s.%s of another package: the nodes are in the state of that package (issue #1785)", d.kind, types.ExprString(x), n.Obj().Pkg().Name(), n.Obj().Name())
	}
	derefArrayIndexes(e, info)
	if why := t.omittedSpec(e, info); why != "" {
		return t.errorf(d.pos, "//lean:%s: %s", d.kind, why)
	}
	if !t.checkStdUses(info.Uses, d.pos) {
		return "sorry"
	}
	sc := &specCtx{f: f, info: info, res: resObjs, d: d, bound: map[types.Object]string{},
		contract: d.kind == "requires" || d.kind == "ensures" || d.kind == "on_panic", ensures: d.kind == "ensures",
		axiom: (d.kind == "ensures" || d.kind == "on_panic") && docHas(f.fd.Doc, "//lean:trusted")}
	switch d.kind {
	case "requires":
		// The heap at the call: old(…) is the same heap.
		sc.heapNow, sc.heapOld = f.heapName, f.heapName
	case "ensures":
		sc.heapNow, sc.heapOld = f.heapName, f.heapOldName
	case "on_panic":
		// The model has no heap after a panic: only old(…) can read one.
		sc.heapOld = f.heapOldName
	case "invariant":
		// The heap at each iteration, and the heap at the call, which the
		// model gets at the start of the function (let old_h ← get).
		sc.heapNow, sc.heapOld = "_h", "old_h"
	case "decreases":
		sc.heapNow = "_h"
	}
	v := sc.expr(e)
	if measure {
		if v.kind != kInt {
			return t.errorf(d.pos, "//lean:decreases needs an integer expression")
		}
		if strings.Trim(v.s, "0123456789") == "" {
			return v.s // 0.toNat is not a Lean term
		}
		return atom(v.s) + ".toNat"
	}
	if v.kind != kProp {
		return t.errorf(d.pos, "//lean:%s needs a condition", d.kind)
	}
	if sc.axiom {
		sc.readSizes(e)
		return v.s
	}
	if d.kind == "requires" {
		for _, x := range conjuncts(e) {
			f.required = append(f.required, func() string { return strip(sc.expr(x).s) })
		}
	}
	return sc.andConstLen(e, v.s)
}

// andConstLen gives the condition s of e, and the condition with Go's constant
// for each len(a) of an array a that can be missing, such as *p for a nil p: the
// model reads that as an empty array, so s alone could say that its len is 0
// (issue #1262). s stays, as it gives a proof the size of an array that is there.
func (c *specCtx) andConstLen(e ast.Expr, s string) string {
	for _, x := range conjuncts(e) {
		if !c.implied(x) {
			c.constLen = true
			s = "(" + atom(s) + " ∧ " + atom(c.expr(x).s) + ")"
			c.constLen = false
		}
	}
	return s
}

// implied tells if the condition e implies e with Go's constants: each condition
// of it that reads the len of an array that can be missing is true with them, as
// len(*p) == 4 and len(*p) == len(old(*p)), and is not negated or before a ==>.
func (c *specCtx) implied(e ast.Expr) bool {
	if v := c.info.Types[e].Value; v != nil && v.Kind() == constant.Bool && constant.BoolVal(v) || !c.readsArrayLen(e, c.canMiss) {
		return true
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.BinaryExpr:
		if e.Op == token.EQL {
			x, y := c.arrayOfLen(e.X), c.arrayOfLen(e.Y)
			return x != nil && y != nil && x.Len() == y.Len()
		}
		return (e.Op == token.LAND || e.Op == token.LOR) && c.implied(e.X) && c.implied(e.Y)
	case *ast.CallExpr:
		id, ok := ast.Unparen(e.Fun).(*ast.Ident)
		if ok && id.Name == "lean_implies" {
			return !c.readsArrayLen(e.Args[0], c.canMiss) && c.implied(e.Args[1])
		}
		if ok && (id.Name == "lean_forall" || id.Name == "lean_exists") {
			return c.implied(e.Args[0].(*ast.FuncLit).Body.List[0].(*ast.ReturnStmt).Results[0])
		}
	}
	return false
}

// arrayOfLen gives the type of the array a for e = len(a), or nil.
func (c *specCtx) arrayOfLen(e ast.Expr) *types.Array {
	call, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return nil
	}
	if id, ok := ast.Unparen(call.Fun).(*ast.Ident); !ok || c.info.Uses[id] != types.Universe.Lookup("len") {
		return nil
	}
	a, _ := c.info.Types[call.Args[0]].Type.Underlying().(*types.Array)
	return a
}

// conjuncts gives the parts of x && y && z.
func conjuncts(e ast.Expr) []ast.Expr {
	if b, ok := ast.Unparen(e).(*ast.BinaryExpr); ok && b.Op == token.LAND {
		return append(conjuncts(b.X), conjuncts(b.Y)...)
	}
	return []ast.Expr{e}
}

// canMiss tells if the array a is behind a pointer, an index or a call, and not
// a variable or a field of one.
func (c *specCtx) canMiss(a ast.Expr) bool {
	for {
		switch x := ast.Unparen(a).(type) {
		case *ast.Ident:
			return false
		case *ast.SelectorExpr:
			if sel := c.info.Selections[x]; sel == nil || sel.Indirect() {
				return sel != nil
			}
			a = x.X
		case *ast.CallExpr:
			if id, ok := ast.Unparen(x.Fun).(*ast.Ident); !ok || id.Name != "lean_old" {
				return true
			}
			a = x.Args[0]
		default:
			return true
		}
	}
}

// present gives the condition that the array a is there, for a behind pointers
// and indexes of slices and arrays, or "" for another a.
func (c *specCtx) present(a ast.Expr) string {
	raw := c.raw
	c.raw = false
	defer func() { c.raw = raw }()
	var x ast.Expr
	cond := ""
	switch a := ast.Unparen(a).(type) {
	case *ast.Ident:
		return "True"
	case *ast.StarExpr:
		x = a.X
	case *ast.SelectorExpr:
		sel := c.info.Selections[a]
		if sel == nil || len(sel.Index()) != 1 {
			return ""
		}
		x = a.X
	case *ast.IndexExpr:
		x = a.X
		if _, ok := c.info.Types[x].Type.Underlying().(*types.Map); ok {
			return ""
		}
		i := atom(c.expr(a.Index).s)
		cond = "0 ≤ " + i + " ∧ " + i + " < (" + atom(c.expr(x).s) + ".size : Int)"
	default:
		return ""
	}
	if ty := c.info.Types[x].Type; isHeapPtr(ty) {
		return ""
	} else if _, ok := ty.Underlying().(*types.Pointer); ok {
		cond = atom(c.expr(x).s) + " ≠ none"
	}
	switch before := c.present(x); {
	case before == "":
		return ""
	case before == "True" && cond != "":
		return cond
	case cond == "":
		return before
	default:
		return before + " ∧ " + cond
	}
}

type specKind int

const (
	kProp specKind = iota
	kInt
	kSlice // a slice or a string: .size and .at!
	kMap
	kList // a list of addresses of a marked type (//lean:def): .length
	kOther
)

type specVal struct {
	s    string
	kind specKind
}

type specCtx struct {
	f     *funcCtx
	info  *types.Info
	res   map[types.Object]string
	d     directive
	bound map[types.Object]string // variables of quantifiers
	marks int                     // the number of them so far

	contract bool // requires or ensures: a parameter is its value at the call
	ensures  bool // a slice parameter that the function writes is its final value
	old      bool // in old(…)

	// The heap of a function in HeapM (issue #90): heapNow is the Lean name
	// of the heap that the contract reads, and heapOld the one that it reads
	// in old(…). Empty: the contract cannot read the heap.
	heapNow, heapOld string
	// raw: the expression is an argument of a //lean:def function, a value
	// of the model (defArg): typed keeps it as it is.
	raw bool
	// constLen: len(a) of an array is Go's constant (andConstLen).
	constLen bool
	// axiom: the ensures of a //lean:trusted function, which no proof shows. The
	// size of a missing array in the model is not Go's len, so len(*p) == 4 would
	// be false there and prove anything. call gives a len that is right for both.
	axiom bool
}

// leanWord matches a Lean identifier, or a part of one, and a dot before it.
var leanWord = regexp.MustCompile(`\.?(«[^»]*»|[\p{L}_][\p{L}\p{N}_'!?]*)`)

// quantifierName gives the Lean name for the variable v of a quantifier with
// the Lean text body. It is the name of v, if the body has no other use of that
// name: the model can have it for another variable, such as k_1 for a parameter
// k, and the quantifier would capture that one (issue #1264). A name after a
// dot is a field or a part of a longer name, which a variable cannot capture.
func quantifierName(v, body string) string {
	used := map[string]bool{}
	for _, w := range leanWord.FindAllString(body, -1) {
		used[strings.Trim(w, "«»")] = true
	}
	n := leanName(v)
	for i := 1; used[strings.Trim(n, "«»")]; i++ {
		n = leanName(fmt.Sprintf("%s_%d", v, i))
	}
	return n
}

// heap gives the Lean name of the heap that a read of a node reads here:
// the heap now, or in old(…) the heap at the call. It records an error if
// the contract cannot read the heap.
func (c *specCtx) heap() (string, bool) {
	f := c.f
	if !f.heap {
		c.errorf("a contract that reads a //lean:heap node needs a function that uses the heap (this function runs in %s, with no heap)", strings.Trim(f.monad(), "()"))
		return "", false
	}
	if c.old {
		if c.heapOld == "" {
			c.errorf("old(…) of a //lean:heap node is not permitted here")
			return "", false
		}
		if c.heapOld == "old_h" {
			f.usesOldHeap = true
		}
		if c.contract {
			f.heapContract = true
		}
		return c.heapOld, true
	}
	if c.heapNow == "" {
		c.errorf("a read of a //lean:heap node is not permitted here")
		return "", false
	}
	if c.contract {
		f.heapContract = true
	}
	return c.heapNow, true
}

// name gives the Lean name of a variable in a contract.
func (c *specCtx) name(obj types.Object) (string, bool) {
	f := c.f
	if c.ensures && !c.old {
		for i, p := range f.inout {
			if p == obj {
				return f.finalNames[i], true
			}
		}
	}
	if c.contract || c.old {
		if n, ok := f.paramNames[obj]; ok {
			return n, true
		}
		if c.old {
			return "", false
		}
	}
	n, ok := f.names[obj]
	return n, ok
}

func (c *specCtx) errorf(format string, args ...any) specVal {
	return specVal{s: c.f.t.errorf(c.d.pos, "//lean:"+c.d.kind+": "+format, args...), kind: kOther}
}

// typed gives a variable or field of Go type ty as a contract value.
func (c *specCtx) typed(s string, ty types.Type) specVal {
	ty = c.f.t.substType(ty)
	if c.raw {
		return specVal{s: s, kind: kOther}
	}
	if isFloat(ty) {
		// Lean's = on Float is not IEEE equality, and a float is opaque.
		return c.errorf("a float in a contract (a proof knows no value or order of a float; use math.IsNaN and the like in the code)")
	}
	switch {
	case isIntegerParam(ty):
		return specVal{s: "(GoInteger.toGoInt " + atom(s) + ")", kind: kInt}
	case isBool(ty):
		return specVal{s: "(" + s + " = true)", kind: kProp}
	case isSigned(ty):
		return specVal{s: s + ".toInt", kind: kInt}
	case isInteger(ty):
		return specVal{s: "(" + s + ".toNat : Int)", kind: kInt}
	}
	switch ty.Underlying().(type) {
	case *types.Slice, *types.Array:
		return specVal{s: s, kind: kSlice}
	case *types.Map:
		return specVal{s: s, kind: kMap}
	}
	if isString(ty) {
		return specVal{s: s, kind: kSlice}
	}
	return specVal{s: s, kind: kOther}
}

// readsArrayLen tells if e has len(a) for an array a or a pointer to an
// array. Go makes it a constant, but in the model an array is a Slice, and a
// contract such as len(cr.Delta) == 3 must state its size, not be true. For a
// pointer, call gives an error. If is is not nil, a is one for which it is true.
func (c *specCtx) readsArrayLen(e ast.Expr, is func(a ast.Expr) bool) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			return !found
		}
		if id, ok := ast.Unparen(call.Fun).(*ast.Ident); ok {
			if b, ok := c.info.Uses[id].(*types.Builtin); ok && b.Name() == "len" {
				ty := c.info.Types[call.Args[0]].Type
				if _, ok := ty.Underlying().(*types.Array); (ok || isArrayPointer(ty)) && (is == nil || is(call.Args[0])) {
					found = true
				}
			}
		}
		return !found
	})
	return found
}

// anyMapRead tells if e reads a map[any]V in the contract: len(m), m[k], has(m, k) or
// m == nil. The model of the map has no value for these if a key is not plain (anymap.go).
func (c *specCtx) anyMapRead(e ast.Expr) bool {
	is := func(e ast.Expr) bool { return c.f.t.isAnyMap(c.info.Types[e].Type) }
	switch e := e.(type) {
	case *ast.IndexExpr:
		return is(e.X)
	case *ast.BinaryExpr:
		return (e.Op == token.EQL || e.Op == token.NEQ) && (is(e.X) || is(e.Y))
	case *ast.CallExpr:
		fun := identOf(ast.Unparen(e.Fun))
		return fun != nil && len(e.Args) > 0 && is(e.Args[0]) && (fun.Name == "len" || fun.Name == "lean_has")
	}
	return false
}

func (c *specCtx) expr(e ast.Expr) specVal {
	if c.anyMapRead(e) {
		return c.errorf("a contract cannot read a map with an any key (issue #340): write a function with //lean:def, whose Lean text can say m ≠ .other, k.plain = true and m.look k (lean/Go2Lean/AnyMap.lean)")
	}
	tv := c.info.Types[e]
	if tv.Value != nil && (c.constLen || !c.readsArrayLen(e, nil)) {
		switch tv.Value.Kind() {
		case constant.Bool:
			if constant.BoolVal(tv.Value) {
				return specVal{s: "True", kind: kProp}
			}
			return specVal{s: "False", kind: kProp}
		case constant.Int:
			s := tv.Value.ExactString()
			if strings.HasPrefix(s, "-") {
				s = "(" + s + ")"
			}
			return specVal{s: s, kind: kInt}
		case constant.String:
			return specVal{s: stringLit(constant.StringVal(tv.Value)), kind: kSlice}
		}
		return c.errorf("unsupported constant")
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		return c.expr(e.X)
	case *ast.Ident:
		obj := c.info.Uses[e]
		if _, ok := obj.(*types.Nil); ok {
			return specVal{s: "none", kind: kOther}
		}
		if n, ok := c.bound[obj]; ok {
			return specVal{s: n, kind: kInt}
		}
		if c.d.kind == "on_panic" && !c.old {
			if _, ok := c.res[obj]; ok {
				return c.errorf("a function that panics has no result %s", e.Name)
			}
			if slices.Contains(c.f.inout, obj) {
				return c.errorf("the function writes %s, and the model does not know what it wrote before a panic: write old(%s) for the value at the call", e.Name, e.Name)
			}
		}
		if n, ok := c.res[obj]; ok {
			if c.old {
				return c.errorf("old cannot name the result")
			}
			return c.typed(n, obj.Type())
		}
		if v, ok := obj.(*types.Var); ok && c.d.kind == "decreases" && c.f.curLoop == nil && c.f.isNamedResult(v) {
			return c.errorf("the measure of a function is its value at the call, which has no result %s", e.Name)
		}
		if n, ok := c.name(obj); ok {
			return c.typed(n, obj.Type())
		}
		if l, _, ok := c.f.t.sentinelIn(c.info, e); ok {
			return specVal{s: l, kind: kOther}
		}
		if fld, ok := c.f.t.stateVars[obj]; ok {
			// A package-level variable that changes (issue #134): a field
			// of the heap here, or of the heap at the call in old(…).
			if !c.f.heap {
				return c.errorf("a contract that reads the package-level variable %s needs a function that reads or writes the variables that change (this function runs in %s, with no state)", e.Name, strings.Trim(c.f.monad(), "()"))
			}
			h, ok := c.heap()
			if !ok {
				return specVal{kind: kOther}
			}
			return c.typed(h+"."+fld, obj.Type())
		}
		if c.old {
			return c.errorf("old can name only parameters and package-level variables that change")
		}
		if p, ok := c.f.t.aliasPlace[obj]; ok {
			return c.errorf("%s is a name for %s, and a contract must name the place itself (docs/design/shared-memory.md 3.7)", e.Name, p)
		}
		return c.errorf("unknown name %s", e.Name)
	case *ast.IndexExpr:
		// The slice and the index are values of the contract language, also
		// in an argument of a //lean:def function (raw).
		raw := c.raw
		c.raw = false
		x, i := c.expr(e.X), c.expr(e.Index)
		c.raw = raw
		if mt, ok := c.info.Types[e.X].Type.Underlying().(*types.Map); ok {
			return c.typed(c.f.t.mapFind(atom(x.s), atom(c.mapKey(i, mt)), mt, nil), mt.Elem())
		}
		if x.kind != kSlice || i.kind != kInt {
			return c.errorf("unsupported index expression")
		}
		var elem types.Type = types.Typ[types.Byte] // a string
		switch u := c.info.Types[e.X].Type.Underlying().(type) {
		case *types.Slice:
			elem = u.Elem()
		case *types.Array:
			elem = u.Elem()
		}
		idx := atom(i.s) + ".toNat"
		if _, err := strconv.Atoi(i.s); err == nil {
			idx = "(Int.toNat " + i.s + ")" // 0.toNat is not a Lean term
		}
		return c.typed("("+atom(x.s)+".at! "+idx+")", elem)
	case *ast.SelectorExpr:
		sel, ok := c.info.Selections[e]
		if !ok || sel.Kind() != types.FieldVal {
			if l, _, ok := c.f.t.sentinelIn(c.info, e); ok {
				return specVal{s: l, kind: kOther}
			}
			// A constant variable of another package of the program.
			if v, ok := c.info.Uses[e.Sel].(*types.Var); ok && sel == nil && c.f.t.isDep(v.Pkg()) {
				l, _, why := c.f.t.depVarOf(v)
				if why != "" {
					return c.errorf("%s. %s", why, depVarFix(v))
				}
				return c.typed(l, v.Type())
			}
			return c.errorf("unsupported selector")
		}
		if why := hiddenPromotion(sel, c.f.t.pkg); why != "" {
			return c.errorf("%s", why)
		}
		if name := noModelField(sel.Recv(), e.Sel.Name); name != "" {
			return c.errorf("the field " + name + " has no model")
		}
		if isHeapPtr(c.info.Types[e.X].Type) {
			// A read of a node: the value at the address in the heap of
			// the contract, or the zero value if it is nil (Heap.at!).
			if why := c.f.t.noNodeRead(c.f.t.funcObj(c.f.fd), c.info.Types[e.X].Type); why != "" {
				return c.errorf("%s", why)
			}
			x := c.expr(e.X)
			h, ok := c.heap()
			if !ok {
				return specVal{kind: kOther}
			}
			return c.typed("(Heap.at! "+h+" "+atom(x.s)+")."+leanField(e.Sel.Name), sel.Type())
		}
		x := c.expr(e.X)
		base := atom(x.s)
		if _, isPtr := c.info.Types[e.X].Type.Underlying().(*types.Pointer); isPtr {
			// In a contract, a nil pointer reads as the zero value; guard it with p != nil.
			base = "(" + base + ".getD default)"
		}
		return c.typed(base+"."+modelField(sel.Recv(), e.Sel.Name), sel.Type())
	case *ast.StarExpr:
		if isHeapPtr(c.info.Types[e.X].Type) {
			if why := c.f.t.noNodeRead(c.f.t.funcObj(c.f.fd), c.info.Types[e.X].Type); why != "" {
				return c.errorf("%s", why)
			}
			x := c.expr(e.X)
			h, ok := c.heap()
			if !ok {
				return specVal{kind: kOther}
			}
			return c.typed("(Heap.at! "+h+" "+atom(x.s)+")", c.info.Types[e].Type)
		}
		x := c.expr(e.X)
		pt := c.info.Types[e.X].Type.Underlying().(*types.Pointer)
		return c.typed("("+atom(x.s)+".getD default)", pt.Elem())
	case *ast.UnaryExpr:
		x := c.expr(e.X)
		switch {
		case e.Op == token.NOT && x.kind == kProp:
			return specVal{s: "(¬ " + atom(x.s) + ")", kind: kProp}
		case e.Op == token.SUB && x.kind == kInt:
			return specVal{s: "(-" + atom(x.s) + ")", kind: kInt}
		case e.Op == token.ADD && x.kind == kInt:
			return x
		}
		return c.errorf("unsupported operator %s", e.Op)
	case *ast.BinaryExpr:
		x, y := c.expr(e.X), c.expr(e.Y)
		switch e.Op {
		case token.LAND, token.LOR:
			if x.kind != kProp || y.kind != kProp {
				return c.errorf("%s needs conditions", e.Op)
			}
			op := " ∧ "
			if e.Op == token.LOR {
				op = " ∨ "
			}
			return specVal{s: "(" + atom(x.s) + op + atom(y.s) + ")", kind: kProp}
		case token.EQL, token.NEQ:
			if why := c.f.t.sysCompare(c.info, e); why != "" {
				return c.errorf("%s", why)
			}
			// x == nil on an interface: the nil case of its sum type.
			for _, pair := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
				if id, ok := ast.Unparen(pair[1]).(*ast.Ident); ok {
					if _, isNil := c.info.Uses[id].(*types.Nil); isNil {
						nilName := ""
						if it := c.f.t.ifaceOf(c.info.Types[pair[0]].Type); it != nil {
							nilName = leanName(it.Name()) + ".nil"
						} else if isAny(c.info.Types[pair[0]].Type) {
							nilName = c.f.t.anyNil()
						}
						if nilName != "" {
							v := c.expr(pair[0])
							op := " = "
							if e.Op == token.NEQ {
								op = " ≠ "
							}
							return specVal{s: "(" + atom(v.s) + op + nilName + ")", kind: kProp}
						}
					}
				}
			}
			// err == X, for a value X of a string error type.
			for _, pair := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
				ref, ok := c.f.t.stringError(c.info, pair[1])
				if !ok || !isError(c.info.Types[pair[0]].Type) || isNil(c.info, pair[0]) {
					continue
				}
				s := "(" + ref.isStringError("Err.isStr", c.expr(pair[0]).s, c.expr(pair[1]).s) + " = true)"
				if e.Op == token.NEQ {
					s = "(¬ " + s + ")"
				}
				return specVal{s: s, kind: kProp}
			}
			// err == ErrX: err is the sentinel ErrX.
			if isError(c.info.Types[e.X].Type) && isError(c.info.Types[e.Y].Type) {
				for _, pair := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
					if _, id, ok := c.f.t.sentinelIn(c.info, pair[1]); ok {
						s := "(Err.isSentinel " + atom(c.expr(pair[0]).s) + " " + strconv.Quote(id) + " = true)"
						if e.Op == token.NEQ {
							s = "(¬ " + s + ")"
						}
						return specVal{s: s, kind: kProp}
					}
				}
				if !isNil(c.info, e.X) && !isNil(c.info, e.Y) {
					return c.errorf("== on two errors needs nil, a package-level variable with an errors.New value or a value of a string error type")
				}
			}
			// m == nil on a map: the map is nil.
			for _, pair := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
				if isNil(c.info, pair[1]) && isMap(c.info.Types[pair[0]].Type) {
					v := c.expr(pair[0])
					want := "false"
					if e.Op == token.NEQ {
						want = "true"
					}
					return specVal{s: "(" + atom(v.s) + ".live = " + want + ")", kind: kProp}
				}
			}
			// s == nil on a slice: a local variable, or a result of the function.
			for _, pair := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
				if isNil(c.info, pair[1]) && isSliceType(c.info.Types[pair[0]].Type) && !isNetBytes(c.info.Types[pair[0]].Type) {
					return c.sliceNil(pair[0], e.Op == token.NEQ)
				}
			}
			// f == nil on a function value: none.
			for _, pair := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
				if _, isFunc := c.info.Types[pair[0]].Type.Underlying().(*types.Signature); isFunc && isNil(c.info, pair[1]) {
					v := c.expr(pair[0])
					want := ".isNone"
					if e.Op == token.NEQ {
						want = ".isSome"
					}
					return specVal{s: "(" + atom(v.s) + want + " = true)", kind: kProp}
				}
			}
			// Reject == and != where the model compares values instead of Go
			// addresses, error/time identity or floats (issues #1177, #1252 and
			// #1253). Type parameters stay allowed here (#1122).
			if !isNil(c.info, e.X) && !isNil(c.info, e.Y) {
				for _, side := range []ast.Expr{e.X, e.Y} {
					ty := types.Unalias(c.f.t.substType(c.info.Types[side].Type))
					if isHeapPtr(ty) {
						continue
					}
					if !isFloat(ty) && c.f.t.comparesFloat(ty) { // typed has the message for a float
						return c.errorf("comparison of %s, which has a float (= in Lean is not == of Go for NaN, 0 and -0)", types.TypeString(ty, c.f.t.qualifier))
					}
					if _, isPtr := ty.Underlying().(*types.Pointer); isPtr {
						return c.errorf("comparison of two pointers (the model has no pointer identity)")
					}
					if containsTime(ty, map[types.Type]bool{}) {
						return c.errorf("comparison of %s with a time.Time in it (Go compares the location and the monotonic clock too: use Equal)", types.TypeString(ty, c.f.t.qualifier))
					}
					if c.f.t.hasNonHeapPointer(ty) {
						return c.errorf("comparison of %s, which has a pointer that is not to a //lean:heap type (the value model compares the pointed-to values, not the addresses)", types.TypeString(ty, c.f.t.qualifier))
					}
					if containsError(ty, map[types.Type]bool{}) {
						return c.errorf("comparison of %s with an error in it (each errors.New makes a new error)", types.TypeString(ty, c.f.t.qualifier))
					}
					if c.f.t.comparesInterface(ty) {
						name := types.TypeString(ty, c.f.t.qualifier)
						if isAny(ty) {
							name = "any" // go/types gives any or interface{}, by its version
						}
						return c.errorf("comparison of %s, which is or has an interface value (Go compares the types and then the values, by their addresses for a pointer or an error, and the model has no addresses)", name)
					}
				}
			}
			switch {
			case x.kind == kProp && y.kind == kProp:
				s := "(" + atom(x.s) + " ↔ " + atom(y.s) + ")"
				if e.Op == token.NEQ {
					s = "(¬ " + s + ")"
				}
				return specVal{s: s, kind: kProp}
			case x.kind == y.kind:
				op := " = "
				if e.Op == token.NEQ {
					op = " ≠ "
				}
				return specVal{s: "(" + atom(x.s) + op + atom(y.s) + ")", kind: kProp}
			}
			return c.errorf("== needs two values of the same kind")
		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			op := map[token.Token]string{token.LSS: " < ", token.LEQ: " ≤ ", token.GTR: " > ", token.GEQ: " ≥ "}[e.Op]
			// Strings and cmp.Ordered type parameters: the order of Go
			// (GoOrdered in Lean).
			xt, yt := c.f.t.substType(c.info.Types[e.X].Type), c.f.t.substType(c.info.Types[e.Y].Type)
			if (isString(xt) && isString(yt)) || (isOrdered(xt) && isOrdered(yt)) {
				return specVal{s: "(" + atom(x.s) + op + atom(y.s) + ")", kind: kProp}
			}
			if x.kind != kInt || y.kind != kInt {
				return c.errorf("%s needs integers or strings", e.Op)
			}
			return specVal{s: "(" + atom(x.s) + op + atom(y.s) + ")", kind: kProp}
		case token.ADD, token.SUB, token.MUL:
			if x.kind != kInt || y.kind != kInt {
				return c.errorf("%s needs integers", e.Op)
			}
			return specVal{s: "(" + atom(x.s) + " " + e.Op.String() + " " + atom(y.s) + ")", kind: kInt}
		case token.QUO, token.REM:
			if x.kind != kInt || y.kind != kInt {
				return c.errorf("%s needs integers", e.Op)
			}
			fn := "Int.tdiv"
			if e.Op == token.REM {
				fn = "Int.tmod"
			}
			return specVal{s: "(" + fn + " " + atom(x.s) + " " + atom(y.s) + ")", kind: kInt}
		}
		return c.errorf("unsupported operator %s", e.Op)
	case *ast.CallExpr:
		return c.call(e)
	}
	return c.errorf("unsupported expression")
}

func (c *specCtx) call(e *ast.CallExpr) specVal {
	// T(x) between integer types, where T holds each value of x: the value
	// does not change, so the contract value is the same integer.
	if tv := c.info.Types[e.Fun]; tv.IsType() && len(e.Args) == 1 {
		from, to := c.info.Types[e.Args[0]].Type, tv.Type
		// string(p) and Progress(s) for `type Progress string`, and the same
		// for bool (issue #113): a named type that is not a struct is an
		// abbrev of its underlying type, so the value is the same.
		if (isString(from) && isString(to)) || (isBool(from) && isBool(to)) {
			return c.expr(e.Args[0])
		}
		froms := []types.Type{c.f.t.substType(from)}
		if isIntegerParam(froms[0]) {
			froms = unionTerms(types.Unalias(from).(*types.TypeParam))
		}
		for _, from := range froms {
			if !isInteger(from) || !isInteger(to) {
				return c.errorf("a conversion other than between integer types, between string types or between bool types")
			}
			fs, ts := isSigned(from), isSigned(to)
			fb, tb := intBits(from), intBits(to)
			if c.info.Types[e.Args[0]].Value == nil && !((fs == ts && fb <= tb) || (!fs && ts && fb < tb)) {
				return c.errorf("a conversion that can change the value (use a wider type)")
			}
		}
		return c.expr(e.Args[0])
	}
	// A call of a //lean:def function: its Lean definition (defs.go).
	if fn := c.defFunc(e); fn != nil {
		return c.defCall(e, fn)
	}
	if isPkgFunc(c.info, e, "errors", "Is") {
		if ref, ok := c.f.t.stringError(c.info, e.Args[1]); ok {
			return specVal{s: "(" + ref.isStringError("Err.hasStr", c.expr(e.Args[0]).s, c.expr(e.Args[1]).s) + " = true)", kind: kProp}
		}
		var target string
		switch {
		case isNil(c.info, e.Args[1]):
			target = "none"
		default:
			l, _, ok := c.f.t.sentinelIn(c.info, e.Args[1])
			if !ok {
				return c.errorf("the target of errors.Is must be nil, a package-level variable with an errors.New value or a value of a string error type")
			}
			target = l
		}
		return specVal{s: "(errorsIs " + atom(c.expr(e.Args[0]).s) + " " + target + " = true)", kind: kProp}
	}
	if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok {
		// A call of a standard library function with a model for contracts,
		// such as strings.Split(s, ":").
		if fn, ok := c.info.Uses[sel.Sel].(*types.Func); ok {
			if m, ok := c.f.t.stdModel(fn); ok && m.contract != "" {
				s := m.contract
				for _, a := range e.Args {
					if !isString(c.info.Types[a].Type) && !isByteSlice(c.info.Types[a].Type) {
						return c.errorf("%s needs string or []byte arguments in a contract", fn.Name())
					}
					s += " " + atom(c.expr(a).s)
				}
				return c.typed("("+s+")", fn.Type().(*types.Signature).Results().At(0).Type())
			}
		}
	}
	if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok && len(e.Args) == 0 && (sel.Sel.Name == "Len" || sel.Sel.Name == "String") {
		// b.Len() and b.String() of a strings.Builder or a bytes.Buffer.
		if s := c.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal && len(s.Index()) == 1 {
			if typ, ptr, ok := stateNamed(c.info.Types[sel.X].Type); ok {
				base := atom(c.expr(sel.X).s)
				if ptr {
					base = "(" + base + ".getD default)"
				}
				if sel.Sel.Name == "Len" {
					return specVal{s: "(" + base + ".data.size : Int)", kind: kInt}
				}
				return c.typed("(Std."+strings.ToLower(typ)+"String "+base+")", types.Typ[types.String])
			}
		}
	}
	if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok && len(e.Args) == 0 && sel.Sel.Name == "Error" && isError(c.info.Types[sel.X].Type) {
		// err.Error(): the text that the model has for the error, "" for nil.
		// It is the text of a call only if no Error method has an effect.
		if why := c.f.t.errorCallEffect(); why != "" {
			return c.errorf("Error() of an error can run the Error method of %s, which the model does not run", why)
		}
		return c.typed("(Err.textOf "+atom(c.expr(sel.X).s)+")", types.Typ[types.String])
	}
	if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok && len(e.Args) == 0 && sel.Sel.Name == "Load" {
		// c.Load() of an atomic.Int64 and the like: the value.
		if s := c.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal && len(s.Index()) == 1 {
			if typ, ptr, ok := stateNamed(c.info.Types[sel.X].Type); ok && typ == "Atomic" && !ptr {
				return c.typed(atom(c.expr(sel.X).s), c.info.Types[e].Type)
			}
		}
	}
	// f(x) where f is a function parameter, or o.f(x) where f is a field
	// of a function type (issue #91): the value that it returns.
	if head, name, sig, ok := c.funcValue(e); ok {
		call, ok := c.funcApp(e, head, name, sig)
		if !ok {
			return specVal{kind: kOther}
		}
		if sig.Results().Len() != 1 {
			return c.errorf("a call of the function %s in a contract needs one result", name)
		}
		rt := sig.Results().At(0).Type()
		return c.typed("(GoM.valueD "+call+" "+atom(c.f.t.zero(rt, nil))+")", rt)
	}
	id, ok := ast.Unparen(e.Fun).(*ast.Ident)
	if !ok {
		return c.errorf("contracts cannot call functions")
	}
	if b, ok := c.info.Uses[id].(*types.Builtin); ok && b.Name() == "len" {
		// Go gives len(p) for a nil p too, so it cannot be the size of *p.
		if isArrayPointer(c.info.Types[e.Args[0]].Type) {
			c.errorf("len(p) of a pointer to an array is a constant in Go, so it does not give the proof the size of the array: write len(*p)")
			return specVal{kind: kInt}
		}
		old := c.old
		c.old = c.old || c.lenAtPanic(e.Args[0])
		if a, ok := c.info.Types[e.Args[0]].Type.Underlying().(*types.Array); ok && (c.constLen || c.axiom && c.canMiss(e.Args[0])) {
			n := strconv.FormatInt(a.Len(), 10)
			if there := c.present(e.Args[0]); there != "" && !c.constLen {
				n = "(if " + there + " then (" + atom(c.expr(e.Args[0]).s) + ".size : Int) else " + n + ")"
			}
			c.old = old
			return specVal{s: n, kind: kInt}
		}
		x := c.expr(e.Args[0])
		c.old = old
		if x.kind == kList {
			return specVal{s: "(" + atom(x.s) + ".length : Int)", kind: kInt}
		}
		if x.kind != kSlice && x.kind != kMap {
			return c.errorf("len needs a slice, a string or a map")
		}
		return specVal{s: "(" + atom(x.s) + ".size : Int)", kind: kInt}
	}
	switch id.Name {
	case "lean_forall", "lean_exists":
		fl, ok := e.Args[0].(*ast.FuncLit)
		if !ok || len(fl.Body.List) != 1 {
			return c.errorf("bad quantifier")
		}
		var vars []*ast.Ident
		var marks []string
		for _, fld := range fl.Type.Params.List {
			for _, n := range fld.Names {
				obj := c.info.Defs[n]
				if obj == nil {
					// CheckExpr does not record Defs; find the object by scope.
					obj = c.info.Scopes[fl.Type].Lookup(n.Name)
				}
				if obj == nil || !isInteger(obj.Type()) {
					return c.errorf("a quantifier variable must be an integer")
				}
				// The variable is a mark until its scope is translated. No
				// Lean text has a NUL.
				c.marks++
				mark := fmt.Sprintf("\x00%d\x00", c.marks)
				c.bound[obj] = mark
				vars, marks = append(vars, n), append(marks, mark)
			}
		}
		ret, ok := fl.Body.List[0].(*ast.ReturnStmt)
		if !ok || len(ret.Results) != 1 {
			return c.errorf("bad quantifier")
		}
		body := c.expr(ret.Results[0])
		if body.kind != kProp {
			return c.errorf("a quantifier needs a condition")
		}
		q := "∀"
		if id.Name == "lean_exists" {
			q = "∃"
		}
		s := strip(body.s)
		var binders []string
		for i, v := range vars {
			ln := quantifierName(v.Name, s)
			s = strings.ReplaceAll(s, marks[i], ln)
			binders = append(binders, "("+ln+" : Int)")
		}
		return specVal{s: "(" + q + " " + strings.Join(binders, " ") + ", " + s + ")", kind: kProp}
	case "lean_returns":
		call, ok := ast.Unparen(e.Args[0]).(*ast.CallExpr)
		if !ok {
			return c.errorf("returns needs a call of a function parameter, such as returns(f(x))")
		}
		head, name, sig, ok := c.funcValue(call)
		if !ok {
			return c.errorf("returns needs a call of a function parameter, such as returns(f(x))")
		}
		app, ok := c.funcApp(call, head, name, sig)
		if !ok {
			return specVal{kind: kOther}
		}
		return specVal{s: "(GoM.Returns " + app + ")", kind: kProp}
	case "lean_length":
		if tn := heapPtrElem(c.info.Types[e.Args[0]].Type); tn != nil {
			// The nodes of a list in the heap (issue #90): only as the
			// measure of a loop that walks it.
			id, _ := ast.Unparen(e.Args[0]).(*ast.Ident)
			if id == nil || c.d.kind != "decreases" {
				return c.errorf("length(p) of a //lean:heap pointer is permitted only in the //lean:decreases of a loop that walks a list, p = p.next, or of a function that calls itself with p.next (issue #90)")
			}
			s, ok := c.f.heapMeasure(c.info.Uses[id], tn, e)
			if !ok || !c.f.heap {
				return c.errorf("length(p) of a //lean:heap pointer needs a loop that steps by p = p.f, or a function that calls itself with p.f for one field f, with p a variable of the function")
			}
			return specVal{s: s, kind: kInt}
		}
		pt, ok := c.info.Types[e.Args[0]].Type.Underlying().(*types.Pointer)
		if !ok {
			return c.errorf("length needs a pointer to a struct with a field that points to the same struct")
		}
		named, ok := pt.Elem().(*types.Named)
		if !ok {
			return c.errorf("length needs a pointer to a struct type")
		}
		if !hasLength(named) {
			return c.errorf("length needs a struct with a field that points to the same struct, and %s has none", named.Obj().Name())
		}
		x := c.expr(e.Args[0])
		name := leanName(named.Obj().Name())
		if t := c.f.t; t.isDep(named.Obj().Pkg()) {
			// The function is in the model of the package of the struct (issue #1955).
			t.useDep(named.Obj().Pkg())
			name = t.depModule(named.Obj().Pkg()) + "." + name
		}
		return specVal{s: "(" + name + ".chainLength " + atom(x.s) + " : Int)", kind: kInt}
	case "lean_implies":
		a, b := c.expr(e.Args[0]), c.expr(e.Args[1])
		if a.kind != kProp || b.kind != kProp {
			return c.errorf("==> needs conditions")
		}
		return specVal{s: "(" + atom(a.s) + " → " + atom(b.s) + ")", kind: kProp}
	case "lean_old":
		saved := c.old
		c.old = true
		v := c.expr(e.Args[0])
		c.old = saved
		return v
	case "lean_entry":
		// The value of a variable when the loop starts: saved before it.
		id, ok := ast.Unparen(e.Args[0]).(*ast.Ident)
		if !ok || c.d.kind != "invariant" {
			return c.errorf("entry(x) needs a variable, in a loop invariant")
		}
		obj := c.info.Uses[id]
		n, ok := c.f.names[obj]
		if !ok {
			return c.errorf("entry(x) needs a variable of the function")
		}
		if c.f.loopInd < 0 {
			return c.errorf("entry(x) needs a loop, or a label that the code jumps back to")
		}
		saved := c.f.tmp(strings.Trim(n, "«»") + "_entry")
		c.f.line(c.f.loopInd, fmt.Sprintf("let %s := %s", saved, n))
		return c.typed(saved, obj.Type())
	case "lean_panicking":
		if c.f.panicking == "" || !c.contract && c.d.kind != "invariant" {
			return c.errorf("panicking() needs a function that calls recover")
		}
		return specVal{s: "(" + c.f.panicking + " = true)", kind: kProp}
	case "lean_ended":
		// done is the binder of the invariant (invariantHead). If a jump leaves the loop,
		// the invariant holds only until the jump (jumpInvariants), so done is there an
		// end of the loop's own. If a jump of an inner loop goes to this one, atTarget
		// repeats the invariant in the inner loop, and gives ended() its value there.
		if _, ok := c.f.curLoop.(ast.Stmt); !ok || c.d.kind != "invariant" {
			c.errorf("ended() is permitted only in an invariant of a loop")
		} else if _, label := c.f.curLoop.(*ast.LabeledStmt); label {
			c.errorf("ended() is not permitted at a label that a goto jumps back to")
		}
		return specVal{s: endedText, kind: kProp}
	case "lean_iterations":
		if c.f.rangeCounter == "" {
			return c.errorf("iterations() is permitted only in an invariant of a range loop")
		}
		return specVal{s: c.f.rangeCounter + ".toInt", kind: kInt}
	case "lean_has":
		mt, ok := c.info.Types[e.Args[0]].Type.Underlying().(*types.Map)
		if !ok {
			return c.errorf("has needs a map")
		}
		m, k := c.expr(e.Args[0]), c.expr(e.Args[1])
		return specVal{s: "(" + atom(m.s) + ".has " + atom(c.mapKey(k, mt)) + " = true)", kind: kProp}
	case "lean_decimal":
		if !isString(c.info.Types[e.Args[0]].Type) {
			return c.errorf("decimal needs a string")
		}
		return specVal{s: "(Strconv.decimal " + atom(c.expr(e.Args[0]).s) + ")", kind: kInt}
	case "lean_perm":
		a, b := c.expr(e.Args[0]), c.expr(e.Args[1])
		if a.kind != kSlice || b.kind != kSlice {
			return c.errorf("perm needs two slices")
		}
		return specVal{s: "(" + atom(a.s) + ".data.toList.Perm " + atom(b.s) + ".data.toList)", kind: kProp}
	}
	return c.errorf("contracts cannot call functions")
}

// funcValue gives the function that the call e of a contract calls, if it
// is a function value: a parameter or a variable f, or a field o.f of a
// function type (issue #91). head is its Lean term, and name its name in
// the messages.
func (c *specCtx) funcValue(e *ast.CallExpr) (head, name string, sig *types.Signature, ok bool) {
	switch x := ast.Unparen(e.Fun).(type) {
	case *ast.Ident:
		v, isVar := c.info.Uses[x].(*types.Var)
		if !isVar {
			return "", "", nil, false
		}
		sig, ok = v.Type().Underlying().(*types.Signature)
		if !ok {
			return "", "", nil, false
		}
		n, known := c.name(v)
		if !known {
			c.errorf("unknown name %s", v.Name())
			return "sorry", v.Name(), sig, true
		}
		return n, v.Name(), sig, true
	case *ast.SelectorExpr:
		s, isSel := c.info.Selections[x]
		if !isSel || s.Kind() != types.FieldVal {
			return "", "", nil, false
		}
		sig, ok = s.Type().Underlying().(*types.Signature)
		if !ok {
			return "", "", nil, false
		}
		return atom(c.expr(x).s), types.ExprString(x), sig, true
	}
	return "", "", nil, false
}

// funcApp translates the call e of the function value head (named name)
// to a GoM term (the call itself, not its value).
func (c *specCtx) funcApp(e *ast.CallExpr, head, name string, sig *types.Signature) (string, bool) {
	if sig.Params().Len() != len(e.Args) {
		c.errorf("wrong number of arguments in the call of %s", name)
		return "", false
	}
	s := "GoFunc.call" + strconv.Itoa(len(e.Args)) + " " + atom(head)
	if len(e.Args) > 4 {
		s = "(GoFunc.get " + atom(head) + ")"
	}
	for i, a := range e.Args {
		av := c.expr(a)
		pt := sig.Params().At(i).Type()
		switch av.kind {
		case kInt:
			s += " (" + c.f.t.leanType(pt, e) + ".ofInt " + atom(av.s) + ")"
		case kProp:
			s += " (decide " + atom(av.s) + ")"
		default:
			s += " " + atom(av.s)
		}
	}
	return "(" + s + ")", true
}

// mapKey gives a key of a map in a contract: an integer of the contract is
// a mathematical integer, so it becomes a value of the key type again.
func (c *specCtx) mapKey(k specVal, mt *types.Map) string {
	if k.kind == kInt {
		return "(" + c.f.t.leanType(mt.Key(), nil) + ".ofInt " + atom(k.s) + ")"
	}
	if k.kind == kProp {
		return "(decide " + atom(k.s) + ")"
	}
	return k.s
}

// hasIntType tells if the binders of a quantifier end in the name of an
// integer type ("i, j int", "c rune"). The type is for the Go type checker: a
// variable of the type rune can be the argument of a function of a rune. The
// quantifier is over the mathematical integers.
func hasIntType(binders string) bool {
	for _, ty := range []string{"int", "int8", "int16", "int32", "int64", "uint", "uint8", "uint16", "uint32", "uint64", "rune", "byte"} {
		if strings.HasSuffix(binders, " "+ty) {
			return true
		}
	}
	return false
}

// rewriteContract rewrites the contract syntax that is not Go into calls
// that go/types can check:
//
//	forall i, j int :: e   →  lean_forall(func(i, j int) bool { return e })
//	exists i int :: e      →  lean_exists(func(i int) bool { return e })
//	a ==> b                →  lean_implies(a, b)
//	old(e)                 →  lean_old(e)
//	perm(a, b)             →  lean_perm(a, b)
//	has(m, k)              →  lean_has(m, k)
//	entry(x)               →  lean_entry(x)
//	decimal(s)             →  lean_decimal(s)
//	returns(f(x))          →  lean_returns(f(x))
//	panicking()            →  lean_panicking()
//	ended()                →  lean_ended()
func rewriteContract(s string) (string, error) {
	s = strings.TrimSpace(s)
	// A quantifier at the top level extends to the end of s.
	if q, ok := quantifierAt(s, 0); ok {
		rest := s[len(q)+1:]
		k := indexOutsideLiterals(rest, "::")
		if k < 0 {
			return "", fmt.Errorf("%s needs ::", q)
		}
		binders, body := rest[:k], rest[k+2:]
		binders = strings.TrimSpace(binders)
		if !hasIntType(binders) {
			binders += " int"
		}
		b, err := rewriteContract(body)
		if err != nil {
			return "", err
		}
		return fmt.Sprintf("lean_%s(func(%s) bool { return %s })", q, binders, b), nil
	}
	// Split at the first top-level ==>, before a top-level quantifier.
	depth := 0
	for i := 0; i < len(s); i++ {
		if e := literalEnd(s, i); e > i {
			i = e - 1
			continue
		}
		switch s[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		}
		if depth != 0 {
			continue
		}
		if _, ok := quantifierAt(s, i); ok {
			a, err := rewriteGroups(s[:i])
			if err != nil {
				return "", err
			}
			b, err := rewriteContract(s[i:])
			if err != nil {
				return "", err
			}
			return a + b, nil
		}
		if strings.HasPrefix(s[i:], "==>") {
			a, err := rewriteContract(s[:i])
			if err != nil {
				return "", err
			}
			b, err := rewriteContract(s[i+3:])
			if err != nil {
				return "", err
			}
			return "lean_implies(" + a + ", " + b + ")", nil
		}
	}
	return rewriteGroups(s)
}

// rewriteGroups rewrites the inside of each parenthesized group, and the
// names old and perm. A string or rune literal is kept as it is.
func rewriteGroups(s string) (string, error) {
	var b strings.Builder
	for i := 0; i < len(s); {
		if e := literalEnd(s, i); e > i {
			b.WriteString(s[i:e])
			i = e
			continue
		}
		if s[i] == '(' {
			depth, j := 0, i
			for ; j < len(s); j++ {
				if e := literalEnd(s, j); e > j {
					j = e - 1
					continue
				}
				if s[j] == '(' {
					depth++
				} else if s[j] == ')' {
					depth--
					if depth == 0 {
						break
					}
				}
			}
			if j == len(s) {
				return "", fmt.Errorf("( without )")
			}
			inner, err := rewriteArgs(s[i+1 : j])
			if err != nil {
				return "", err
			}
			b.WriteString("(" + inner + ")")
			i = j + 1
			continue
		}
		for _, name := range contractFuncs {
			if strings.HasPrefix(s[i:], name+"(") && (i == 0 || (!isIdentByte(s[i-1]) && s[i-1] != '.')) {
				b.WriteString("lean_")
			}
		}
		b.WriteByte(s[i])
		i++
	}
	return b.String(), nil
}

// rewriteArgs rewrites each comma-separated part of the inside of a group.
func rewriteArgs(s string) (string, error) {
	var parts []string
	depth, start := 0, 0
	for i := 0; i < len(s); i++ {
		if e := literalEnd(s, i); e > i {
			i = e - 1
			continue
		}
		switch s[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		case ',':
			if depth == 0 {
				parts = append(parts, s[start:i])
				start = i + 1
			}
		}
	}
	parts = append(parts, s[start:])
	// A quantifier has commas in its binders: keep the part after it whole.
	for i, p := range parts {
		if _, ok := quantifierAt(strings.TrimSpace(p), 0); ok {
			parts = append(parts[:i], strings.Join(parts[i:], ","))
			break
		}
	}
	for i, p := range parts {
		r, err := rewriteContract(p)
		if err != nil {
			return "", err
		}
		parts[i] = r
	}
	return strings.Join(parts, ", "), nil
}

// contractFuncs are the functions that only contracts have.
var contractFuncs = []string{"old", "perm", "length", "has", "iterations", "entry", "decimal", "returns", "panicking", "ended"}

// quantifierAt tells if s has "forall " or "exists " at i, as a word.
func quantifierAt(s string, i int) (string, bool) {
	for _, q := range []string{"forall", "exists"} {
		if strings.HasPrefix(s[i:], q+" ") && (i == 0 || !isIdentByte(s[i-1])) {
			return q, true
		}
	}
	return "", false
}

func isIdentByte(c byte) bool {
	return c == '_' || c >= '0' && c <= '9' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z'
}

// literalEnd tells where a Go string or rune literal that starts at s[i]
// ends: the index after its closing quote. An interpreted string or a rune
// can have escapes (\" and \\); a raw string ends at the next backquote.
// If no literal starts at i, it returns i. If the literal has no end, it
// returns len(s), and the Go parser reports the error.
func literalEnd(s string, i int) int {
	if i >= len(s) {
		return i
	}
	q := s[i]
	switch q {
	case '`':
		if k := strings.IndexByte(s[i+1:], '`'); k >= 0 {
			return i + 1 + k + 1
		}
		return len(s)
	case '"', '\'':
		for j := i + 1; j < len(s); j++ {
			switch s[j] {
			case '\\':
				j++
			case q:
				return j + 1
			}
		}
		return len(s)
	}
	return i
}

// indexOutsideLiterals is strings.Index, but it does not look inside string
// and rune literals.
func indexOutsideLiterals(s, sep string) int {
	for i := 0; i < len(s); i++ {
		if e := literalEnd(s, i); e > i {
			i = e - 1
			continue
		}
		if strings.HasPrefix(s[i:], sep) {
			return i
		}
	}
	return -1
}
