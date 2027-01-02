package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
)

// The abstract execution of a body for the pairs of places that can share
// memory (issue #913; sharepairs.go has the state).
//
// It has two uses. findShareSums runs each function of the package on
// parameters that share nothing, and keeps what a return gives: which parts
// of the results share memory with a parameter, and which parts of the
// results share memory with each other. checkPairs runs the body of a
// function that is translated, with these summaries, and rejects
//
//   - a write to the memory of a pair, when the other name of the memory can
//     be read after the write, or is given to the call that writes;
//   - a parameter that the caller gets back, or a variable of the package,
//     with two names for one memory in it, or for memory that another
//     parameter or variable has;
//   - a function whose results share memory with each other, as a function
//     value or as a method that an interface can call: the caller does not
//     know the function, so it cannot know the pair.
//
// The state is a may-share relation: a branch adds its pairs, a loop runs
// until the pairs do not change, and only an assignment to a variable, a
// field or an element with a known index removes the pairs of the old value.

// pairFlow runs one body.
type pairFlow struct {
	t    *translator
	ids  *shareIDs
	body *ast.BlockStmt
	// ghosts are the parameters as they were at the call, by index, and
	// ghostOf gives the index of each.
	params   []*types.Var
	ghosts   []*types.Var
	ghostOf  map[*types.Var]int
	inout    map[*types.Var]bool // the parameters that the caller gets back
	results  []*types.Var        // the values of a return
	named    []*types.Var        // the named results, or nil
	loops    []*pairLoop
	labels   map[string]shareState // the states of the gotos to each label
	gotos    bool                  // labels changed
	nloop    map[ast.Stmt]int
	overs    map[ast.Stmt]*types.Var // the value of X of each range statement
	overLoop map[*types.Var]overLoop // the loop of each value of overs
	sumIDs   *shareIDs
	pass     map[*types.Var]int // the index of the running loop that each loop variable gives
	addr     map[*types.Var]bool
	// kept has a variable for each parameter that the caller gets back and that the
	// body sets to nil: the value from before that, which the model keeps for the
	// caller (keepParam). It is a name for the memory of the parameter that lives to
	// the end of the body (issue #1624). keptOf gives the parameter of each.
	kept, keptOf map[*types.Var]*types.Var
	// check is nil when the body only gives its summary. quiet: the loop
	// around has not reached its last pass.
	check *pairCheck
	quiet int
	group int        // the last group of a call (shareLeaf)
	sum   shareState // the summary: places with no variable (see record)
	used  map[*types.Func]bool
	// shiftCopies has the copies of the body that only move elements (shift.go).
	shiftCopies map[*ast.CallExpr]bool
}

// overLoop is the loop of a value of overs.
type overLoop struct {
	n int // the number of the loop
	// live is the slice variable of the loop, if X is one. The model reads it at each pass
	// (funcCtx.rangeStmt), so a write through it is seen, as in Go.
	live *types.Var
	// place tells that X is a place, and not the result of a call.
	place bool
}

// pairLoop is a statement that break or continue leaves.
type pairLoop struct {
	label     string
	loop      bool // continue goes to it
	brk, cont shareState
}

const (
	sumRes = "#" // a result: "#0"
	sumOld = "o" // a parameter at the call: "o#0"
	sumNew = "n" // a parameter that the function writes, after the call: "n#0"
	// A pair of sumTo and sumFrom is a move in one parameter: after the call, the
	// memory that was at "f#0" is at "t#0" (issue #963).
	sumTo   = "t"
	sumFrom = "f"
)

// isMove tells if the pair r of a summary is a move in a parameter.
func isMove(r sharePair) bool {
	return r.a.path[0][:1] == sumTo || r.a.path[0][:1] == sumFrom
}

func (t *translator) newPairFlow(body *ast.BlockStmt, sig *types.Signature, ft *ast.FuncType, inout []int) *pairFlow {
	fl := &pairFlow{t: t, ids: newShareIDs(), sumIDs: newShareIDs(), overs: map[ast.Stmt]*types.Var{}, overLoop: map[*types.Var]overLoop{}, body: body, ghostOf: map[*types.Var]int{}, inout: map[*types.Var]bool{},
		labels: map[string]shareState{}, nloop: map[ast.Stmt]int{}, pass: map[*types.Var]int{}, addr: map[*types.Var]bool{}, kept: map[*types.Var]*types.Var{}, keptOf: map[*types.Var]*types.Var{},
		sum: newShareState(), used: map[*types.Func]bool{}}
	fl.params = allParams(sig)
	for i, p := range fl.params {
		g := types.NewVar(p.Pos(), p.Pkg(), p.Name(), p.Type())
		fl.ghosts = append(fl.ghosts, g)
		fl.ghostOf[g] = i
	}
	for _, i := range inout {
		if i < len(fl.params) {
			fl.inout[fl.params[i]] = true
		}
	}
	for i := 0; i < sig.Results().Len(); i++ {
		r := sig.Results().At(i)
		fl.results = append(fl.results, types.NewVar(r.Pos(), r.Pkg(), "", r.Type()))
	}
	if ft != nil && ft.Results != nil {
		for _, f := range ft.Results.List {
			for _, id := range f.Names {
				v, _ := t.info.Defs[id].(*types.Var)
				fl.named = append(fl.named, v)
			}
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		if as, ok := n.(*ast.AssignStmt); ok {
			for _, l := range as.Lhs {
				p := fl.setParam(l)
				if p == nil || fl.kept[p] != nil {
					continue
				}
				k := types.NewVar(p.Pos(), p.Pkg(), p.Name(), p.Type())
				fl.kept[p], fl.keptOf[k], fl.inout[k] = k, p, true
			}
		}
		if u, ok := n.(*ast.UnaryExpr); ok && u.Op == token.AND {
			if id, _ := t.placeRoot(u.X); id != nil {
				if v := fl.obj(id); v != nil {
					fl.addr[v] = true
				}
			}
		}
		return true
	})
	return fl
}

// setParam gives the pointer parameter that the caller gets back and that an
// assignment to l sets, or nil. The value is nil, or else the assignment is an error
// of its own (checkParamWrites).
func (fl *pairFlow) setParam(l ast.Expr) *types.Var {
	id, ok := ast.Unparen(l).(*ast.Ident)
	if !ok {
		return nil
	}
	v, _ := fl.t.info.Uses[id].(*types.Var)
	if v == nil || !fl.inout[v] || !slices.Contains(fl.params, v) || !isPointerType(v.Type()) {
		return nil
	}
	return v
}

// paramOf gives the parameter v, or the one whose kept value v is.
func (fl *pairFlow) paramOf(v *types.Var) *types.Var {
	if p := fl.keptOf[v]; p != nil {
		return p
	}
	return v
}

func (fl *pairFlow) obj(id *ast.Ident) *types.Var {
	if v, ok := fl.t.info.Defs[id].(*types.Var); ok {
		return v
	}
	v, _ := fl.t.info.Uses[id].(*types.Var)
	return v
}

// run runs the body on the pairs of the variables of the package.
func (fl *pairFlow) run(global shareState) {
	start := func() shareState {
		s := newShareState()
		for _, p := range global.sorted() {
			s.add(fl.ids, p)
		}
		for i, p := range fl.params {
			if fl.holds(p.Type()) {
				s.add(fl.ids, sharePair{a: sharePlace{v: p}, b: sharePlace{v: fl.ghosts[i]}, exact: true})
			}
		}
		return s
	}
	// A goto runs the body again, until the states of the labels do not
	// change.
	if hasGoto(fl.body) {
		fl.quiet++
		for {
			fl.gotos = false
			fl.block(fl.body.List, start())
			if !fl.gotos {
				break
			}
		}
		fl.quiet--
	}
	if s := fl.block(fl.body.List, start()); s != nil {
		fl.leave(s, fl.body, nil)
	}
}

// holds tells whether a value of the type can hold memory that another name
// can write.
func (fl *pairFlow) holds(ty types.Type) bool {
	return ty != nil && mayHold(ty)
}

// place gives the place of e, if e is a variable or steps from one.
func (fl *pairFlow) place(e ast.Expr) (sharePlace, bool) {
	t := fl.t
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if v := fl.obj(x); v != nil {
			return sharePlace{v: v}, true
		}
	case *ast.SelectorExpr:
		if _, ok := t.info.Selections[x]; !ok {
			v, ok := t.info.Uses[x.Sel].(*types.Var) // a variable of another package
			return sharePlace{v: v}, ok
		}
		if p, ok := fl.place(x.X); ok {
			if steps, ok := fl.fieldSteps(x); ok {
				return p.at(steps...), true
			}
		}
	case *ast.IndexExpr:
		if p, ok := fl.place(x.X); ok {
			if steps, ok := fl.indexSteps(x); ok {
				return p.at(steps...), true
			}
		}
	case *ast.StarExpr:
		if p, ok := fl.place(x.X); ok {
			return p.at("*"), true
		}
	}
	return sharePlace{}, false
}

// writePlace gives the place of e, or the place that the slice expression or
// the address e is of.
func (fl *pairFlow) writePlace(e ast.Expr) (sharePlace, bool) {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SliceExpr:
			e = x.X
			continue
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				e = x.X
				continue
			}
		case *ast.CallExpr:
			if tv, ok := fl.t.info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
				e = x.Args[0]
				continue
			}
		case *ast.IndexExpr:
			// a[1:][0] is an element of a, and so is u[0] for a name u of
			// the part (issue #967): which one is not known.
			if p, ok := fl.place(e); ok {
				return p, true
			}
			p, ok := fl.writePlace(x.X)
			if !ok {
				return p, false
			}
			if _, part := ast.Unparen(x.X).(*ast.SliceExpr); !part {
				steps, ok := fl.indexSteps(x)
				return p.at(steps...), ok
			}
			// A write of a part of an array is an error of its own.
			_, ok = fl.t.typeOf(ast.Unparen(x.X).(*ast.SliceExpr).X).Underlying().(*types.Slice)
			return p.at("s[]"), ok
		case *ast.SelectorExpr:
			if p, ok := fl.place(e); ok {
				return p, true
			}
			if _, ok := fl.t.info.Selections[x]; ok {
				p, ok := fl.writePlace(x.X)
				steps, known := fl.fieldSteps(x)
				return p.at(steps...), ok && known
			}
		case *ast.StarExpr:
			if p, ok := fl.place(e); ok {
				return p, true
			}
			p, ok := fl.writePlace(x.X)
			return p.at("*"), ok
		}
		return fl.place(e)
	}
}

// fieldSteps gives the steps of the selector x from x.X: the field, and the
// embedded fields before it.
func (fl *pairFlow) fieldSteps(x *ast.SelectorExpr) ([]string, bool) {
	sel, ok := fl.t.info.Selections[x]
	if !ok || sel.Kind() != types.FieldVal {
		return nil, false
	}
	// Not sel.Recv(): after u := &t, u.f is now t.f, with the selection of u.f
	// (rewriteAlias, issue #967).
	out, _, ok := stepsOf(fl.t.typeOf(x.X), sel.Index())
	return out, ok
}

// stepsOf gives the steps from a value of type ty through the fields with
// these indexes, and the type of the last one.
func stepsOf(ty types.Type, index []int) ([]string, types.Type, bool) {
	var out []string
	for _, i := range index {
		if p, ok := ty.Underlying().(*types.Pointer); ok {
			out = append(out, "*")
			ty = p.Elem()
		}
		st, ok := ty.Underlying().(*types.Struct)
		if !ok || i >= st.NumFields() {
			return nil, nil, false
		}
		out = append(out, "."+st.Field(i).Name())
		ty = st.Field(i).Type()
	}
	return out, ty, true
}

func (fl *pairFlow) indexSteps(x *ast.IndexExpr) ([]string, bool) {
	ty := fl.t.typeOf(x.X)
	if ty == nil {
		return nil, false
	}
	k := fl.index(x.Index)
	switch u := ty.Underlying().(type) {
	case *types.Slice, *types.Map:
		return []string{"s[" + k + "]"}, true
	case *types.Array:
		return []string{"a[" + k + "]"}, true
	case *types.Pointer:
		if _, ok := u.Elem().Underlying().(*types.Array); ok {
			return []string{"*", "a[" + k + "]"}, true
		}
	}
	return nil, false
}

// index gives the text of an index in a step: a constant, the index of this
// pass of a loop, or nothing.
func (fl *pairFlow) index(e ast.Expr) string {
	if tv, ok := fl.t.info.Types[e]; ok && tv.Value != nil {
		return tv.Value.ExactString()
	}
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		if v := fl.obj(id); v != nil {
			if n, ok := fl.pass[v]; ok {
				return "@" + strconv.Itoa(n)
			}
		}
	}
	return ""
}

// elemStep is the step to an element, with an index, of a value of type ty.
func elemStep(ty types.Type, k string) []string {
	switch u := ty.Underlying().(type) {
	case *types.Array:
		return []string{"a[" + k + "]"}
	case *types.Pointer:
		if _, ok := u.Elem().Underlying().(*types.Array); ok {
			return []string{"*", "a[" + k + "]"}
		}
	}
	return []string{"s[" + k + "]"}
}

// value gives what the value of e shares. The value of a call with more than
// one result has the result i at "#i".
func (fl *pairFlow) value(e ast.Expr) shareVal {
	t := fl.t
	e = ast.Unparen(e)
	ty := t.typeOf(e)
	if _, tuple := ty.(*types.Tuple); !tuple && ty != nil && !fl.holds(ty) {
		return shareVal{}
	}
	if p, ok := fl.place(e); ok {
		return shareVal{leaves: []shareLeaf{{src: p, exact: true, text: types.ExprString(e)}}}
	}
	switch x := e.(type) {
	case *ast.SelectorExpr:
		sel, ok := t.info.Selections[x]
		if !ok {
			return shareVal{} // a function of a package
		}
		if sel.Kind() != types.FieldVal {
			// A method value holds its receiver.
			return fl.inside(fl.receiver(x, sel))
		}
		if steps, ok := fl.fieldSteps(x); ok {
			return fl.value(x.X).part(steps...).copied()
		}
		return fl.inside(fl.value(x.X))
	case *ast.IndexExpr:
		if steps, ok := fl.indexSteps(x); ok {
			return fl.value(x.X).part(steps...).copied()
		}
	case *ast.StarExpr:
		return fl.value(x.X).part("*").copied()
	case *ast.UnaryExpr:
		if x.Op != token.AND {
			return shareVal{}
		}
		return fl.address(x.X)
	case *ast.SliceExpr:
		return fl.slice(x)
	case *ast.TypeAssertExpr:
		return fl.value(x.X).part()
	case *ast.CompositeLit:
		return fl.literal(x)
	case *ast.FuncLit:
		return fl.captured(x)
	case *ast.CallExpr:
		return fl.call(x)
	}
	return shareVal{}
}

// address gives the value of &x.
func (fl *pairFlow) address(x ast.Expr) shareVal {
	if p, ok := fl.place(x); ok {
		return shareVal{leaves: []shareLeaf{{dst: []string{"*"}, src: p, exact: true, cell: true}}}
	}
	switch y := ast.Unparen(x).(type) {
	case *ast.CompositeLit:
		return fl.value(y).under("*")
	case *ast.SelectorExpr:
		if steps, ok := fl.fieldSteps(y); ok {
			return fl.value(y.X).part(steps...).under("*")
		}
	case *ast.IndexExpr:
		if steps, ok := fl.indexSteps(y); ok {
			return fl.value(y.X).part(steps...).under("*")
		}
	}
	return fl.inside(fl.value(x))
}

// moved gives the value of a slice with the elements of v at other indexes, which are
// not known: v[i:] (issue #968), or slices.Delete(v, i, j) (issue #964).
func (v shareVal) moved() shareVal {
	var out shareVal
	for _, l := range v.leaves {
		if len(l.dst) == 0 {
			l.srcLong, l.exact = true, false
		}
		l.dst, l.text = movedElem(l.dst), ""
		out.leaves = append(out.leaves, l)
	}
	for _, r := range v.rels {
		r.a, r.b = sharePlace{path: movedElem(r.a.path)}, sharePlace{path: movedElem(r.b.path)}
		r.exact, r.aLong, r.bLong = false, true, true
		out.rels = append(out.rels, r)
	}
	return out
}

// movedElem gives the path of an element after a move.
func movedElem(path []string) []string {
	if len(path) == 0 || !isIndexStep(path[0]) {
		return path
	}
	return joinPath([]string{"s[]"}, path[1:])
}

// slice gives the value of a slice expression.
func (fl *pairFlow) slice(x *ast.SliceExpr) shareVal {
	ty := fl.t.typeOf(x.X)
	if ty == nil {
		return shareVal{}
	}
	fromStart := x.Low == nil
	if x.Low != nil {
		tv := fl.t.info.Types[x.Low]
		fromStart = tv.Value != nil && tv.Value.ExactString() == "0"
	}
	var steps []string
	switch u := ty.Underlying().(type) {
	case *types.Array:
	case *types.Pointer:
		if _, ok := u.Elem().Underlying().(*types.Array); !ok {
			return shareVal{}
		}
		steps = []string{"*"}
	default:
		v := fl.value(x.X)
		if !fromStart {
			return v.moved()
		}
		for i := range v.leaves {
			l := &v.leaves[i]
			l.text = ""
			l.srcLong = l.srcLong || len(l.dst) == 0
		}
		for i := range v.rels {
			v.rels[i].aLong, v.rels[i].bLong = true, true
		}
		return v
	}
	// A part of an array: the elements are the variables of the array.
	var v shareVal
	if p, ok := fl.place(x.X); ok {
		v.leaves = []shareLeaf{{src: p.at(steps...), exact: true, cell: true}}
	} else {
		v = fl.value(x.X).part(steps...)
	}
	var out shareVal
	for _, l := range v.leaves {
		l.dst, l.src, l.text = []string{"s[]"}, l.src.at("a[]"), ""
		l.exact, l.cell, l.dstLong, l.srcLong = false, true, true, true
		out.leaves = append(out.leaves, l)
	}
	return out
}

// literal gives the value of a composite literal.
func (fl *pairFlow) literal(x *ast.CompositeLit) shareVal {
	ty := fl.t.typeOf(x)
	if ty == nil {
		return shareVal{}
	}
	if p, ok := ty.Underlying().(*types.Pointer); ok {
		// {…} for &T{…} in a literal of pointers.
		return fl.elements(x, p.Elem()).under("*")
	}
	return fl.elements(x, ty)
}

func (fl *pairFlow) elements(x *ast.CompositeLit, ty types.Type) shareVal {
	var out shareVal
	if st, ok := ty.Underlying().(*types.Struct); ok {
		for i, el := range x.Elts {
			name := ""
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				if id, ok := kv.Key.(*ast.Ident); ok {
					name = id.Name
				}
				el = kv.Value
			} else if i < st.NumFields() {
				name = st.Field(i).Name()
			}
			out.add(fl.value(el).under("." + name))
		}
		return out
	}
	_, isMap := ty.Underlying().(*types.Map)
	next := 0
	for _, el := range x.Elts {
		k := strconv.Itoa(next)
		if kv, ok := el.(*ast.KeyValueExpr); ok {
			k = fl.index(kv.Key)
			if isMap {
				out.add(fl.value(kv.Key).under("k[]"))
			} else if n, err := strconv.Atoi(k); err == nil {
				next = n
			}
			el = kv.Value
		}
		next++
		out.add(fl.value(el).under(elemStep(ty, k)...))
	}
	return out
}

// captured gives the value of a function literal: it holds each variable
// around it that it uses.
func (fl *pairFlow) captured(x *ast.FuncLit) shareVal {
	var out shareVal
	seen := map[*types.Var]bool{}
	ast.Inspect(x.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			v, _ := fl.t.info.Uses[id].(*types.Var)
			if v == nil || v.IsField() || seen[v] || in(x, posNode(v.Pos())) || !fl.holds(v.Type()) && !fl.addr[v] {
				return true
			}
			seen[v] = true
			out.leaves = append(out.leaves, shareLeaf{src: sharePlace{v: v}, cell: true})
		}
		return true
	})
	return out
}

// posNode is a position as a node.
type posNode token.Pos

func (p posNode) Pos() token.Pos { return token.Pos(p) }
func (p posNode) End() token.Pos { return token.Pos(p) }

// inside gives a value that can hold any part of v.
func (fl *pairFlow) inside(v shareVal) shareVal {
	var out shareVal
	for _, l := range v.leaves {
		l.dst, l.exact, l.text = nil, false, ""
		l.dstLong, l.srcLong = true, true
		out.leaves = append(out.leaves, l)
	}
	for _, r := range v.rels {
		out.rels = append(out.rels, sharePair{cell: r.cell, aLong: true, bLong: true})
	}
	return out
}

// insides gives the results held of a call, where each one can hold any part
// of each argument. related: two results can share memory because of the
// function. If not, they do so only where two parts of an argument do.
func (fl *pairFlow) insides(args []shareVal, held []int, related bool) shareVal {
	var out shareVal
	cell := false
	for _, a := range args {
		for _, r := range a.rels {
			related, cell = true, cell || r.cell
		}
	}
	for n, i := range held {
		ri := sumRes + strconv.Itoa(i)
		for _, a := range args {
			out.add(fl.inside(a).under(ri))
		}
		for _, j := range held[:n] {
			if related {
				out.rels = append(out.rels, sharePair{a: sharePlace{path: []string{ri}},
					b: sharePlace{path: []string{sumRes + strconv.Itoa(j)}}, cell: cell, aLong: true, bLong: true})
			}
		}
	}
	return out
}

// args gives the values that the parameters of the call c get, the receiver
// first, and the place of each argument (to compare it with the arguments
// that the call writes).
func (fl *pairFlow) args(c *ast.CallExpr, sig *types.Signature) []shareVal {
	t := fl.t
	var out []shareVal
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if s, ok := t.info.Selections[sel]; ok && s.Kind() == types.MethodVal {
			out = append(out, fl.receiver(sel, s))
		}
	}
	n := -1
	if sig != nil && sig.Variadic() && !c.Ellipsis.IsValid() {
		n = sig.Params().Len() - 1
	}
	var rest shareVal
	for i, a := range c.Args {
		if n >= 0 && i >= n {
			rest.add(fl.value(a).under("s[" + strconv.Itoa(i-n) + "]"))
			continue
		}
		out = append(out, fl.value(a))
	}
	if n >= 0 {
		out = append(out, rest)
	}
	return out
}

// receiver gives the value that the receiver of the method sel gets: s is
// the selection of sel.
func (fl *pairFlow) receiver(sel *ast.SelectorExpr, s *types.Selection) shareVal {
	ptr := false
	if sig, ok := s.Obj().Type().(*types.Signature); ok && sig.Recv() != nil {
		_, ptr = sig.Recv().Type().Underlying().(*types.Pointer)
	}
	// The embedded fields of a promoted method.
	steps, xt, ok := stepsOf(fl.t.typeOf(sel.X), s.Index()[:len(s.Index())-1])
	if !ok {
		steps, xt = nil, fl.t.typeOf(sel.X)
	}
	_, xptr := xt.Underlying().(*types.Pointer)
	recv := shareVal{}
	if p, ok := fl.place(sel.X); ok {
		recv.leaves = []shareLeaf{{src: p.at(steps...), exact: true}}
	} else {
		recv = fl.value(sel.X).part(steps...)
	}
	switch {
	case ptr && !xptr:
		recv = recv.under("*")
		for i := range recv.leaves {
			recv.leaves[i].cell = true
		}
	case !ptr && xptr && !types.IsInterface(xt):
		recv = recv.part("*").copied()
	}
	return recv
}

// call gives the results of a call.
func (fl *pairFlow) call(c *ast.CallExpr) shareVal {
	t := fl.t
	if tv, ok := t.info.Types[c.Fun]; ok && tv.IsType() {
		if len(c.Args) != 1 {
			return shareVal{}
		}
		return fl.value(c.Args[0])
	}
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if b, ok := t.info.Uses[id].(*types.Builtin); ok {
			if b.Name() == "append" && len(c.Args) > 0 {
				return fl.appendTo(c.Args[0], c.Args[1:], c.Ellipsis.IsValid())
			}
			return shareVal{} // make, new: new memory
		}
	}
	// The results that can hold memory.
	// all, and held without the errors: an error of a function that is not
	// known holds no memory that the program can write.
	var all, held []int
	var tys []types.Type
	tuple, isTuple := t.typeOf(c).(*types.Tuple)
	if isTuple {
		for i := 0; i < tuple.Len(); i++ {
			tys = append(tys, tuple.At(i).Type())
		}
	} else if ty := t.typeOf(c); ty != nil {
		tys = append(tys, ty)
	}
	for i, ty := range tys {
		if !fl.holds(ty) {
			continue
		}
		all = append(all, i)
		if !isError(ty) {
			held = append(held, i)
		}
	}
	if len(all) == 0 {
		return shareVal{}
	}
	fn := t.callee(c)
	var sig *types.Signature
	if fn != nil {
		fn = fn.Origin()
		sig, _ = fn.Type().(*types.Signature)
	} else if ty := t.typeOf(c.Fun); ty != nil {
		sig, _ = ty.Underlying().(*types.Signature)
	}
	args := fl.args(c, sig)
	// Each part of an argument is a group: what two results have of it, the
	// summary says. Two parts of P{s, s} are two groups.
	for _, a := range args {
		groups := map[int]int{}
		for i, l := range a.leaves {
			g, ok := groups[l.group]
			if !ok || l.group == 0 {
				fl.group++
				g = fl.group
				groups[l.group] = g
			}
			a.leaves[i].group = g
		}
	}
	var out shareVal
	if sum, ok := fl.summary(c, fn, sig); ok {
		out = fl.instance(c, sum, args)
	} else if sums, ok := fl.implSummaries(c); ok {
		// A method of an interface: one of its implementations.
		for _, sum := range sums {
			out.add(fl.instance(c, sum, args))
		}
	} else if fn != nil && !t.isProgramFunc(fn) {
		out = fl.library(c, fn, args, held, tys)
	} else {
		// A function that is not known: each result can hold any part of
		// each argument. No two parts of the results share memory with
		// each other because of the function (checkFuncPairs), and a
		// function literal cannot return memory that it captures. A
		// function with no body can do anything.
		out = fl.insides(args, held, fn != nil && fn.Type().(*types.Signature).Recv() == nil)
	}
	if !isTuple {
		out = out.part(sumRes + "0")
	}
	return out.unique()
}

// isProgramFunc tells whether fn is a function that go2lean translates, or a
// method of an interface: not one of the standard library.
func (t *translator) isProgramFunc(fn *types.Func) bool {
	if fn.Pkg() == nil || fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
		return true
	}
	sig, _ := fn.Type().(*types.Signature)
	return sig != nil && sig.Recv() != nil && types.IsInterface(sig.Recv().Type())
}

// summary gives the summary of the function fn that c calls, if it is known.
func (fl *pairFlow) summary(c *ast.CallExpr, fn *types.Func, sig *types.Signature) (shareState, bool) {
	t := fl.t
	if fn == nil || sig == nil || fn.Pkg() == nil || sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
		return nil, false
	}
	if fn.Pkg() == t.pkg {
		fl.used[fn] = true
	}
	return t.shareSumOf(fn)
}

// implSummaries gives the summaries of the methods that a call through an
// interface can call, if they are all known.
func (fl *pairFlow) implSummaries(c *ast.CallExpr) ([]shareState, bool) {
	if it, _ := fl.t.ifaceCall(c); it == nil {
		return nil, false
	}
	var out []shareState
	for _, m := range fl.t.implMethods(c) {
		if m.Pkg() == fl.t.pkg {
			fl.used[m.Origin()] = true
		}
		sum, ok := fl.t.shareSumOf(m)
		if !ok {
			return nil, false
		}
		out = append(out, sum)
	}
	return out, true
}

// shareSumOf gives the summary of a function of the program.
func (t *translator) shareSumOf(fn *types.Func) (shareState, bool) {
	fn = fn.Origin()
	if fn.Pkg() == t.pkg {
		if t.shareSums == nil {
			t.findShareSums()
		}
		return t.shareSums.of(fn)
	}
	if !t.isDep(fn.Pkg()) {
		return nil, false
	}
	t.depInOut(fn) // analyses the package
	return t.opts.depPairs[fn.Pkg().Path()].ofKey(funcKey(fn))
}

// instance gives the results of the call c of a function with the summary
// sum.
func (fl *pairFlow) instance(c *ast.CallExpr, sum shareState, args []shareVal) shareVal {
	var out shareVal
	type part struct {
		arg  int
		in   []string // the place in the argument
		at   []string // the place in the results
		pair sharePair
	}
	var parts []part
	generic := fl.genericHolds(c)
	for _, r := range sum.sorted() {
		if r.param && !generic || isMove(r) {
			continue
		}
		if !strings.HasPrefix(r.a.path[0], sumRes) {
			r = r.flip()
		}
		if strings.HasPrefix(r.b.path[0], sumRes) {
			out.rels = append(out.rels, r)
			continue
		}
		kind, num, _ := strings.Cut(r.b.path[0], "#")
		k, _ := strconv.Atoi(num)
		if k >= len(args) {
			continue
		}
		v := args[k].part(r.b.path[1:]...)
		for _, l := range v.leaves {
			if !r.cell {
				// The result is a copy of the place in the argument, but
				// q := id(&x) still points to x.
				l = l.copied()
			}
			l.dst = joinPath(r.a.path, l.dst)
			l.exact = l.exact && r.exact
			l.dstLong = l.dstLong || r.aLong
			l.srcLong = l.srcLong || r.bLong
			l.old = kind == sumOld && fl.writesArg(c, k)
			if !r.exact {
				l.dst = r.a.path
			}
			out.leaves = append(out.leaves, l)
		}
		parts = append(parts, part{k, r.b.path[1:], r.a.path, r})
	}
	// Two parts of an argument that share memory, in two parts of the
	// results.
	for i, x := range parts {
		for _, y := range parts[:i+1] {
			if x.arg != y.arg {
				continue
			}
			for _, r := range args[x.arg].rels {
				for _, r := range []sharePair{r, r.flip()} {
					if comparablePaths(r.a.path, x.in) && comparablePaths(r.b.path, y.in) {
						at := func(p part, q []string) sharePlace {
							if p.pair.exact && len(q) > len(p.in) {
								return sharePlace{path: joinPath(p.at, q[len(p.in):])}
							}
							return sharePlace{path: p.at}
						}
						out.rels = append(out.rels, sharePair{a: at(x, r.a.path), b: at(y, r.b.path), cell: r.cell, aLong: true, bLong: true})
					}
				}
			}
		}
	}
	return out
}

// genericHolds tells whether a type argument of the function or the receiver
// of the call c holds memory (or is not known).
func (fl *pairFlow) genericHolds(c *ast.CallExpr) bool {
	t := fl.t
	var lists []*types.TypeList
	fun := ast.Unparen(c.Fun)
	switch x := fun.(type) {
	case *ast.IndexExpr:
		fun = ast.Unparen(x.X)
	case *ast.IndexListExpr:
		fun = ast.Unparen(x.X)
	}
	id, _ := fun.(*ast.Ident)
	if sel, ok := fun.(*ast.SelectorExpr); ok {
		id = sel.Sel
		if s, ok := t.info.Selections[sel]; ok {
			sig, _ := s.Obj().Type().(*types.Signature)
			if sig == nil || sig.Recv() == nil {
				return true
			}
			ty := types.Unalias(sig.Recv().Type())
			if p, ok := ty.(*types.Pointer); ok {
				ty = types.Unalias(p.Elem())
			}
			if n, ok := ty.(*types.Named); ok {
				lists = append(lists, n.TypeArgs())
			}
		}
	}
	if id != nil {
		lists = append(lists, t.info.Instances[id].TypeArgs)
	}
	n := 0
	for _, l := range lists {
		for i := 0; i < l.Len(); i++ {
			n++
			if fl.holds(t.substType(l.At(i))) {
				return true
			}
		}
	}
	return n == 0
}

// writesArg tells whether the call c writes its argument k (the receiver is
// 0 for a method).
func (fl *pairFlow) writesArg(c *ast.CallExpr, k int) bool {
	fn := fl.t.calledFunc(c)
	if fn == nil {
		return false
	}
	for _, i := range fl.t.inoutOf(fn) {
		if i == k {
			return true
		}
	}
	return false
}

// library gives the results of a call of a function of the standard library.
func (fl *pairFlow) library(c *ast.CallExpr, fn *types.Func, args []shareVal, held []int, tys []types.Type) shareVal {
	t := fl.t
	var out shareVal
	all := func(related bool) shareVal { return fl.insides(args, held, related) }
	if t.isStdAppend(c) {
		v := fl.appendTo(c.Args[0], c.Args[1:], c.Ellipsis.IsValid())
		if movesElems[fn.Name()] {
			v = v.moved()
		}
		return v.under(sumRes + "0")
	}
	if _, ok := t.aliasCall(c); ok {
		return all(true) // bytes.Cut
	}
	switch fn.Pkg().Path() + "." + funcKey(fn) {
	case "encoding/csv.NewReader", "encoding/csv.NewWriter":
		return shareVal{} // csv.go accepts only the uses that the model has
	case "bytes.NewReader":
		return all(true) // stdReads does not say so: see readerUse
	case "io.ReadAll":
		return shareVal{} // new memory, also of a bytes.Reader
	case "cmp.Or", "slices.MaxFunc", "slices.MinFunc":
		return all(false) // one of the arguments, or an element of one
	case "fmt.Errorf", "errors.Join", "errors.Unwrap":
		// The error holds the errors that it wraps.
		for _, a := range args {
			out.add(fl.inside(a).under(sumRes + "0"))
		}
		return out
	}
	r, listed := stdReadsOf(fn)
	_, modeled := t.stdModel(fn)
	switch {
	case listed && r.elems:
		var some []int
		for _, i := range held {
			if u, ok := tys[i].Underlying().(*types.Slice); ok && !fl.holds(u.Elem()) {
				continue // slices.Clone of values
			}
			if m, ok := tys[i].Underlying().(*types.Map); ok && isPkgFunc(t.info, c, "maps", "Clone") && !fl.holds(m.Key()) && !fl.holds(m.Elem()) {
				continue // maps.Clone of values
			}
			some = append(some, i)
		}
		return fl.insides(args, some, false)
	case listed && r.alias, !listed && !modeled && t.stateOpOf(c) == nil:
		return all(true)
	}
	return shareVal{}
}

// movesElems are the append functions of slices whose result has the elements of the
// argument at other indexes.
var movesElems = map[string]bool{"Insert": true, "Delete": true, "DeleteFunc": true, "Compact": true, "CompactFunc": true, "Replace": true}

// appendTo gives the value of append(a, xs...), or of a function such as
// slices.Insert, whose result has the elements of a and of the others.
func (fl *pairFlow) appendTo(a ast.Expr, xs []ast.Expr, spread bool) shareVal {
	out := shareVal{}
	v := fl.value(a)
	for _, l := range v.leaves {
		if len(l.dst) == 0 {
			l.dstLong = true
		}
		out.leaves = append(out.leaves, l)
	}
	out.rels = v.rels
	st, ok := fl.t.typeOf(a).Underlying().(*types.Slice)
	if !ok || !fl.holds(st.Elem()) {
		return out
	}
	for i, x := range xs {
		if b, ok := fl.t.typeOf(x).Underlying().(*types.Basic); ok && b.Kind() != types.UntypedNil {
			continue // an index, or the bytes of a string
		}
		w := fl.value(x)
		if spread && i == len(xs)-1 {
			// The elements of x are copied.
			w = w.part("s[]").copied()
		}
		for j := range w.leaves {
			w.leaves[j].text = ""
		}
		out.add(w.under("s[]"))
	}
	return out
}

// pairDest is the target of an assignment.
type pairDest struct {
	at     sharePlace
	strong bool // the place is one variable: its old value is gone
	text   string
}

// dest gives the target l of an assignment.
func (fl *pairFlow) dest(l ast.Expr) (pairDest, bool) {
	if isBlank(l) {
		return pairDest{}, false
	}
	p, ok := fl.place(l)
	if !ok {
		return pairDest{}, false // a place in the result of a call
	}
	d := pairDest{at: p, strong: true}
	for _, s := range p.path {
		if isIndexStep(s) && s[2:len(s)-1] == "" || s == "k[]" {
			d.strong = false
		}
	}
	if !hasCall(fl.t.info, l) {
		d.text = types.ExprString(l)
	}
	return d, true
}

func hasPathPrefix(p, prefix []string) bool {
	if len(p) < len(prefix) {
		return false
	}
	for i := range prefix {
		if p[i] != prefix[i] {
			return false
		}
	}
	return true
}

// assign gives the state after the parts "#i" of v go into the targets.
func (fl *pairFlow) assign(s shareState, dests map[int]pairDest, v shareVal) shareState {
	if s == nil {
		return nil
	}
	target := func(path []string) (pairDest, sharePlace, bool) {
		if len(path) == 0 {
			return pairDest{}, sharePlace{}, false
		}
		i, _ := strconv.Atoi(path[0][1:])
		d, ok := dests[i]
		return d, d.at.at(path[1:]...), ok
	}
	gone := func(p sharePlace) bool {
		for _, d := range dests {
			if d.strong && d.at.v == p.v && hasPathPrefix(p.path, d.at.path) {
				return true
			}
		}
		return false
	}
	// weak: each pair of s stays.
	weak := true
	for _, d := range dests {
		weak = weak && !d.strong
	}
	// The new pairs, numbered in the order that they come in.
	news := newShareState()
	add := func(r sharePair) {
		if r.a.v == r.b.v && r.exact && samePath(r.a.path, r.b.path) {
			return // one variable, and one place in it
		}
		if weak && s.hasPair(fl.ids, r) {
			return
		}
		news.add(fl.ids, r)
	}
	look := s.lookup()
	for _, l := range v.leaves {
		d, at, ok := target(l.dst)
		if !ok {
			continue
		}
		at.known = fl.ids.find(at)
		// rows[i] = append(rows[i], x), t.kids[i] = t.kids[i].next: the old
		// value of the target moves.
		self := d.text != "" && (l.text == d.text || strings.HasPrefix(l.text, d.text+".") || strings.HasPrefix(l.text, d.text+"["))
		if !l.old && !self && !gone(l.src) {
			add(sharePair{a: at, b: l.src, exact: l.exact, cell: l.cell, aLong: l.dstLong, bLong: l.srcLong})
		}
		for _, m := range look.of(l.src) {
			if gone(m.y) {
				continue
			}
			r := sharePair{a: at, b: m.y, exact: l.exact && m.pair.exact, cell: l.cell && (m.pair.cell || m.behind), param: m.pair.param,
				aLong: l.dstLong || m.pair.aLong, bLong: l.srcLong || m.pair.bLong}
			if l.exact {
				r.a = at.at(m.rest...)
			}
			if refSteps(m.rest) > 0 || !m.pair.exact {
				r.cell = r.cell || m.pair.cell
			}
			add(r)
		}
	}
	look.shares(v, func(r sharePair) {
		_, a, ok := target(r.a.path)
		_, b, ok2 := target(r.b.path)
		if ok && ok2 {
			r.a, r.b = a, b
			add(r)
		}
	})
	out := s.clone()
	for _, d := range dests {
		if d.strong {
			out = fl.drop(out, d.at)
		}
	}
	out, _ = out.join(fl.ids, news)
	return out.bound(fl.ids, 0)
}

// samePath: the two paths are one place, not two elements with an index that
// is not known.
func samePath(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] || isIndexStep(a[i]) && (a[i][2] == ']' || a[i][2] == '<') {
			return false
		}
	}
	return true
}

// drop gives the state after the place d gets another value: with no pair of
// its old value. A pair of a value around d (t := *p, before t.items = nil)
// becomes the pairs of its other fields.
func (fl *pairFlow) drop(s shareState, d sharePlace) shareState {
	under := func(p sharePlace) bool { return p.v == d.v && hasPathPrefix(p.path, d.path) }
	around := func(p sharePlace) bool {
		return p.v == d.v && len(p.path) < len(d.path) && hasPathPrefix(d.path, p.path)
	}
	return s.replace(fl.ids, func(r sharePair) (out []sharePair, stays bool) {
		if under(r.a) || under(r.b) {
			return nil, false
		}
		if !around(r.a) && !around(r.b) {
			return nil, true
		}
		for _, q := range fl.split(r, d) {
			for _, q := range fl.split(q.flip(), d) {
				out = append(out, q)
			}
		}
		return out, false
	})
}

func (fl *pairFlow) split(r sharePair, d sharePlace) []sharePair {
	if r.a.v != d.v || len(r.a.path) >= len(d.path) || !hasPathPrefix(d.path, r.a.path) {
		return []sharePair{r}
	}
	// The other name of a variable sees the assignment. A parameter as it
	// was at the call does not.
	_, ghost := fl.ghostOf[r.b.v]
	ty := fl.typeAt(r.a)
	if ty == nil {
		return []sharePair{r}
	}
	step := d.path[len(r.a.path)]
	if isRefStep(step) && !ghost || r.cell && !ghost {
		return []sharePair{r}
	}
	next := func(step string) sharePair {
		q := r
		q.a = r.a.at(step)
		if r.exact {
			q.b = r.b.at(step)
		}
		return q
	}
	switch u := ty.Underlying().(type) {
	case *types.Pointer:
		if step == "*" {
			return fl.split(next("*"), d)
		}
	case *types.Struct:
		var out []sharePair
		for i := 0; i < u.NumFields(); i++ {
			f := "." + u.Field(i).Name()
			switch {
			case f == step && len(r.a.path)+1 == len(d.path):
			case f == step:
				out = append(out, fl.split(next(f), d)...)
			case fl.holds(u.Field(i).Type()):
				out = append(out, next(f))
			}
		}
		return out
	}
	return []sharePair{r}
}

// typeAt gives the type of a place, or nil.
func (fl *pairFlow) typeAt(p sharePlace) types.Type {
	ty := fl.t.substType(p.v.Type())
	for _, s := range p.path {
		switch u := ty.Underlying().(type) {
		case *types.Pointer:
			if s != "*" {
				return nil
			}
			ty = u.Elem()
		case *types.Struct:
			found := false
			for i := 0; i < u.NumFields() && !found; i++ {
				if "."+u.Field(i).Name() == s {
					ty, found = u.Field(i).Type(), true
				}
			}
			if !found {
				return nil
			}
		case *types.Slice:
			ty = u.Elem()
		case *types.Array:
			ty = u.Elem()
		case *types.Map:
			if s == "k[]" {
				ty = u.Key()
			} else {
				ty = u.Elem()
			}
		default:
			return nil
		}
		ty = fl.t.substType(ty)
	}
	return ty
}

// set gives the state after the assignment of the expressions rhs to lhs.
func (fl *pairFlow) set(s shareState, lhs, rhs []ast.Expr, at ast.Node) shareState {
	if s == nil {
		return nil
	}
	dests := map[int]pairDest{}
	for i, l := range lhs {
		if p := fl.setParam(l); p != nil && fl.kept[p] != nil {
			// The model keeps the first value (keepParam), so the pairs of an
			// earlier one stay.
			val := shareVal{leaves: []shareLeaf{{src: sharePlace{v: p}, exact: true}}}
			s = fl.assign(s, map[int]pairDest{0: {at: sharePlace{v: fl.kept[p]}}}, val.under(sumRes+"0"))
		}
		if d, ok := fl.dest(l); ok {
			dests[i] = d
		}
	}
	var v shareVal
	if len(lhs) == len(rhs) {
		for i, r := range rhs {
			v.add(fl.value(r).under(sumRes + strconv.Itoa(i)))
		}
	} else if len(rhs) == 1 {
		v = fl.value(rhs[0])
		if _, call := ast.Unparen(rhs[0]).(*ast.CallExpr); !call {
			v = v.under(sumRes + "0") // v, ok := m[k]
		}
	}
	if st, ok := at.(*ast.AssignStmt); ok && fl.t.permutes(st) {
		// a, b = b, a: each target has the pairs of the value that it takes. No
		// value stays where it was, so it is not a pair with its old place.
		group := 0
		if fl.oneEach(st, dests) {
			fl.group++
			group = fl.group
		}
		for i := range v.leaves {
			v.leaves[i].old, v.leaves[i].group = true, group
		}
	}
	out := fl.assign(s, dests, v)
	fl.checkGlobals(out, dests, at)
	fl.checkReadStores(out, dests, at)
	return out
}

// oneEach tells if no value gets into two places in st, which permutes its
// targets, also where two targets are one place: each two targets that can be
// one place swap, as in a[i], a[j] = a[j], a[i], or have indexes that differ, as
// a[i] and a[i+1]. In a[i], a[j], a[k] = a[k], a[i], a[j] with i == j, the value
// of a[i] gets into a[i] and a[k].
func (fl *pairFlow) oneEach(st *ast.AssignStmt, dests map[int]pairDest) bool {
	if len(dests) != len(st.Lhs) {
		return false
	}
	for i, x := range st.Lhs {
		for j, y := range st.Lhs[:i] {
			a, b := dests[i].at, dests[j].at
			if a.v != b.v || !comparablePaths(a.path, b.path) {
				continue
			}
			swap := types.ExprString(st.Rhs[i]) == types.ExprString(y) && types.ExprString(st.Rhs[j]) == types.ExprString(x)
			if len(a.path) != len(b.path) || !swap && !fl.t.indexesDiffer(x, y) {
				return false
			}
		}
	}
	return true
}

// indexesDiffer tells if x and y are two elements of one value, a[i+c] and
// a[i+d] with constants c and d that are not equal. The constants are small, so
// i+c and i+d differ also if they wrap.
func (t *translator) indexesDiffer(x, y ast.Expr) bool {
	split := func(e ast.Expr) (base string, off int64, ok bool) {
		ix, ok := ast.Unparen(e).(*ast.IndexExpr)
		if !ok || hasCall(t.info, e) {
			return "", 0, false
		}
		i := ast.Unparen(ix.Index)
		if b, isSum := i.(*ast.BinaryExpr); isSum && (b.Op == token.ADD || b.Op == token.SUB) {
			c := t.info.Types[b.Y].Value
			if c == nil {
				return "", 0, false
			}
			if off, ok = constant.Int64Val(constant.ToInt(c)); !ok || off < -32 || off > 32 {
				return "", 0, false
			}
			if b.Op == token.SUB {
				off = -off
			}
			i = ast.Unparen(b.X)
		}
		return types.ExprString(ix.X) + "[" + types.ExprString(i), off, true
	}
	a, c, ok := split(x)
	b, d, ok2 := split(y)
	return ok && ok2 && a == b && c != d
}

// block runs a list of statements. The variables that it declares end with
// it.
func (fl *pairFlow) block(list []ast.Stmt, s shareState) shareState {
	var gone []*types.Var
	for _, st := range list {
		s = fl.stmt(st, s, "")
		for _, v := range fl.declared(st) {
			if m := fl.t.moveOf(fl.body); m == nil || v != m.h {
				gone = append(gone, v) // leave has the pairs of h for the caller
			}
		}
	}
	return fl.forget(s, gone)
}

// declared gives the variables that the statement st declares in its block.
func (fl *pairFlow) declared(st ast.Stmt) []*types.Var {
	var out []*types.Var
	add := func(e ast.Expr) {
		if id, ok := e.(*ast.Ident); ok {
			if v, ok := fl.t.info.Defs[id].(*types.Var); ok {
				out = append(out, v)
			}
		}
	}
	switch st := st.(type) {
	case *ast.AssignStmt:
		if st.Tok == token.DEFINE {
			for _, l := range st.Lhs {
				add(l)
			}
		}
	case *ast.DeclStmt:
		if gd, ok := st.Decl.(*ast.GenDecl); ok {
			for _, sp := range gd.Specs {
				if vs, ok := sp.(*ast.ValueSpec); ok {
					for _, id := range vs.Names {
						add(id)
					}
				}
			}
		}
	case *ast.RangeStmt:
		if st.Tok == token.DEFINE {
			add(st.Key)
			add(st.Value)
		}
	case *ast.LabeledStmt:
		return fl.declared(st.Stmt)
	}
	return out
}

func (fl *pairFlow) forget(s shareState, vars []*types.Var) shareState {
	if s == nil || len(vars) == 0 {
		return s
	}
	gone := map[*types.Var]bool{}
	for _, v := range vars {
		gone[v] = true
	}
	return s.filter(func(p sharePair) bool { return !gone[p.a.v] && !gone[p.b.v] })
}

// steps gives the state with the index steps of the loop n changed.
func (fl *pairFlow) steps(s shareState, n int, change func(string) string) shareState {
	if s == nil {
		return nil
	}
	this, before := "@"+strconv.Itoa(n)+"]", "<"+strconv.Itoa(n)+"]"
	hit := func(p sharePlace) (sharePlace, bool) {
		found := false
		for i, st := range p.path {
			if len(st) <= 2 || st[2:] != this && st[2:] != before {
				continue
			}
			if to := st[:2] + change(st[2:3]); to != st {
				if !found {
					p.path, p.known = append([]string{}, p.path...), nil
				}
				p.path[i], found = to, true
			}
		}
		return p, found
	}
	return s.replace(fl.ids, func(p sharePair) ([]sharePair, bool) {
		a, inA := hit(p.a)
		b, inB := hit(p.b)
		if !inA && !inB {
			return nil, true
		}
		p.a, p.b = a, b
		return []sharePair{p}, false
	})
}

// loop runs a loop: enter gives the state at the start of the body from the
// state before a pass, and after the state at the end of a pass from the
// state at the end of the body. It gives the state after the loop.
func (fl *pairFlow) loop(st ast.Stmt, label string, s shareState, enter, body, after func(shareState) shareState, ends bool) shareState {
	if s == nil {
		return nil
	}
	n, ok := fl.nloop[st]
	if !ok {
		n = len(fl.nloop) + 1
		fl.nloop[st] = n
	}
	l := &pairLoop{label: label, loop: true}
	fl.loops = append(fl.loops, l)
	pass := func(in shareState) (shareState, shareState) {
		l.brk, l.cont = nil, nil
		at := enter(in.clone())
		out := body(at.clone())
		out, _ = out.join(fl.ids, l.cont)
		return at, after(out)
	}
	fl.quiet++
	for {
		_, out := pass(s)
		out = fl.steps(out, n, func(string) string { return "<" + strconv.Itoa(n) + "]" })
		next, changed := s.clone().join(fl.ids, out)
		steps := fl.ids.steps
		s = next.bound(fl.ids, 0)
		if !changed && fl.ids.steps == steps {
			break
		}
	}
	fl.quiet--
	at, _ := pass(s)
	fl.loops = fl.loops[:len(fl.loops)-1]
	var out shareState
	if ends {
		out = at
	}
	out, _ = out.join(fl.ids, l.brk)
	return fl.steps(out, n, func(string) string { return "]" })
}

// counts tells whether the variable v has another value in each pass of the
// loop st: it only grows, or only shrinks, by the post statement.
func (fl *pairFlow) counts(v *types.Var, st ast.Stmt, body *ast.BlockStmt) bool {
	if fl.addr[v] {
		return false
	}
	ok := true
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				if id, isID := ast.Unparen(l).(*ast.Ident); isID && fl.t.info.Uses[id] == v {
					ok = false
				}
			}
		case *ast.IncDecStmt:
			if id, isID := ast.Unparen(n.X).(*ast.Ident); isID && fl.t.info.Uses[id] == v {
				ok = false
			}
		case *ast.RangeStmt:
			for _, e := range []ast.Expr{n.Key, n.Value} {
				if id, isID := e.(*ast.Ident); isID && fl.t.info.Uses[id] == v {
					ok = false
				}
			}
		}
		return ok
	})
	return ok
}

// stmt gives the state after the statement st, or nil if nothing runs after
// it.
func (fl *pairFlow) stmt(st ast.Stmt, s shareState, label string) shareState {
	if ls, ok := st.(*ast.LabeledStmt); ok {
		s, _ = s.join(fl.ids, fl.labels[ls.Label.Name])
		return fl.stmt(ls.Stmt, s, ls.Label.Name)
	}
	if s == nil || st == nil {
		return s
	}
	switch st := st.(type) {
	case *ast.BlockStmt:
		return fl.block(st.List, s)
	case *ast.AssignStmt:
		fl.writes(st, s)
		s = fl.calls(st, s)
		if st.Tok != token.ASSIGN && st.Tok != token.DEFINE {
			return s
		}
		s = fl.set(s, st.Lhs, st.Rhs, st)
		if m := fl.t.moveOf(fl.body); m != nil && m.def == st {
			s = m.movedPairs(s)
		}
		return s
	case *ast.DeclStmt:
		if gd, ok := st.Decl.(*ast.GenDecl); ok {
			for _, sp := range gd.Specs {
				vs, ok := sp.(*ast.ValueSpec)
				if !ok || gd.Tok != token.VAR {
					continue
				}
				fl.writes(vs, s)
				s = fl.calls(vs, s)
				var lhs []ast.Expr
				for _, id := range vs.Names {
					lhs = append(lhs, id)
				}
				s = fl.set(s, lhs, vs.Values, vs)
			}
		}
		return s
	case *ast.ReturnStmt:
		fl.writes(st, s)
		s = fl.calls(st, s)
		fl.leave(s, st, st.Results)
		return nil
	case *ast.IfStmt:
		s = fl.stmt(st.Init, s, "")
		fl.writes(st, s)
		s = fl.calls(st.Cond, s)
		out := fl.block(st.Body.List, s.clone())
		other := s
		if st.Else != nil {
			other = fl.stmt(st.Else, s.clone(), "")
		}
		out, _ = out.join(fl.ids, other)
		return fl.forgetInit(out, st.Init)
	case *ast.ForStmt:
		return fl.forStmt(st, s, label)
	case *ast.RangeStmt:
		return fl.rangeStmt(st, s, label)
	case *ast.SwitchStmt:
		s = fl.stmt(st.Init, s, "")
		fl.writes(st, s)
		s = fl.calls(st.Tag, s)
		return fl.forgetInit(fl.clauses(st.Body.List, s, label, nil), st.Init)
	case *ast.TypeSwitchStmt:
		s = fl.stmt(st.Init, s, "")
		fl.writes(st, s)
		s = fl.calls(st.Assign, s)
		fl.writes(st.Assign, s)
		var x ast.Expr
		if a, ok := st.Assign.(*ast.AssignStmt); ok && len(a.Rhs) == 1 {
			x = a.Rhs[0]
		}
		return fl.forgetInit(fl.clauses(st.Body.List, s, label, x), st.Init)
	case *ast.SelectStmt:
		return fl.clauses(st.Body.List, s, label, nil)
	case *ast.BranchStmt:
		fl.branch(st, s)
		if st.Tok == token.FALLTHROUGH {
			return s
		}
		return nil
	case *ast.ExprStmt:
		fl.writes(st, s)
		s = fl.calls(st, s)
		if c, ok := ast.Unparen(st.X).(*ast.CallExpr); ok {
			if isBuiltinCall(fl.t.info, c, "panic") {
				return nil
			}
		}
		return s
	}
	fl.writes(st, s)
	return fl.calls(st, s)
}

func (fl *pairFlow) forgetInit(s shareState, init ast.Stmt) shareState {
	if init == nil {
		return s
	}
	return fl.forget(s, fl.declared(init))
}

// copyElems gives the state after copy(dst, src): each element of dst can be
// one of src.
func (fl *pairFlow) copyElems(s shareState, c *ast.CallExpr) shareState {
	st, ok := fl.t.typeOf(c.Args[0]).Underlying().(*types.Slice)
	if !ok || !fl.holds(st.Elem()) {
		return s
	}
	p, ok := fl.writePlace(c.Args[0])
	if !ok {
		return s
	}
	d := map[int]pairDest{0: {at: p.at("s[]")}}
	return fl.assign(s, d, fl.value(c.Args[1]).part("s[]").copied().under(sumRes+"0"))
}

func (fl *pairFlow) forStmt(st *ast.ForStmt, s shareState, label string) shareState {
	s = fl.stmt(st.Init, s, "")
	if s == nil {
		return nil
	}
	if inc, ok := st.Post.(*ast.IncDecStmt); ok {
		if id, ok := ast.Unparen(inc.X).(*ast.Ident); ok {
			if v, _ := fl.t.info.Uses[id].(*types.Var); v != nil && declares(st, v) && fl.counts(v, st, st.Body) {
				defer fl.running(v, st)()
			}
		}
	}
	out := fl.loop(st, label, s, func(s shareState) shareState {
		if st.Cond != nil {
			fl.writes(st, s)
			s = fl.calls(st.Cond, s)
		}
		return s
	}, func(s shareState) shareState {
		return fl.block(st.Body.List, s)
	}, func(s shareState) shareState {
		return fl.stmt(st.Post, s, "")
	}, st.Cond != nil)
	return fl.forgetInit(out, st.Init)
}

// running marks v as the index of the passes of the loop st, until the
// function that it gives is called.
func (fl *pairFlow) running(v *types.Var, st ast.Stmt) func() {
	n, ok := fl.nloop[st]
	if !ok {
		n = len(fl.nloop) + 1
		fl.nloop[st] = n
	}
	fl.pass[v] = n
	return func() { delete(fl.pass, v) }
}

func (fl *pairFlow) rangeStmt(st *ast.RangeStmt, s shareState, label string) shareState {
	fl.writes(st, s)
	s = fl.calls(st.X, s)
	ty := fl.t.typeOf(st.X)
	if s == nil || ty == nil {
		return s
	}
	// over is the value of X, which Go computes one time.
	// Each pass of a loop around this one has the same variable, or the
	// state would have more pairs after each pass.
	over := fl.overs[st]
	if over == nil {
		over = types.NewVar(token.NoPos, nil, "the range value", ty)
		fl.overs[st] = over
	}
	if !lenOnly(st, ty) {
		s = fl.assign(s, map[int]pairDest{0: {at: sharePlace{v: over}, strong: true}}, fl.value(st.X).under(sumRes+"0"))
	}
	if _, ok := fl.nloop[st]; !ok {
		fl.nloop[st] = len(fl.nloop) + 1
	}
	lp := overLoop{n: fl.nloop[st]}
	_, lp.place = fl.place(st.X)
	if _, slice := ty.Underlying().(*types.Slice); slice {
		if id, ok := ast.Unparen(st.X).(*ast.Ident); ok {
			lp.live = fl.obj(id)
		}
	}
	fl.overLoop[over] = lp
	this := "@" + strconv.Itoa(fl.nloop[st])
	key, val := shareVal{}, shareVal{}
	leaf := func(steps ...string) shareVal {
		return shareVal{leaves: []shareLeaf{{src: sharePlace{v: over, path: steps}, exact: true}}}
	}
	switch u := ty.Underlying().(type) {
	case *types.Slice, *types.Array, *types.Pointer:
		val = leaf(elemStep(ty, this)...)
		if id, ok := st.Key.(*ast.Ident); ok && id.Name != "_" {
			if v := fl.obj(id); v != nil && st.Tok == token.DEFINE && fl.counts(v, st, st.Body) {
				defer fl.running(v, st)()
			}
		}
	case *types.Map:
		val = leaf("s[" + this + "]")
		if fl.holds(u.Key()) {
			key = leaf("k[]")
		}
	case *types.Basic, *types.Chan:
		if id, ok := st.Key.(*ast.Ident); ok && id.Name != "_" {
			if v := fl.obj(id); v != nil && st.Tok == token.DEFINE && fl.counts(v, st, st.Body) {
				defer fl.running(v, st)()
			}
		}
	default:
		// The values that an iterator gives.
		key, val = fl.inside(leaf()), fl.inside(leaf())
	}
	out := fl.loop(st, label, s, func(s shareState) shareState { return s }, func(s shareState) shareState {
		dests := map[int]pairDest{}
		var v shareVal
		for i, e := range []ast.Expr{st.Key, st.Value} {
			if e == nil {
				continue
			}
			if d, ok := fl.dest(e); ok {
				dests[i] = d
				if fl.holds(fl.typeAt(d.at)) {
					v.add([]shareVal{key, val}[i].under(sumRes + strconv.Itoa(i)))
				}
			}
		}
		s = fl.assign(s, dests, v)
		fl.checkGlobals(s, dests, st)
		return fl.block(st.Body.List, s)
	}, func(s shareState) shareState { return s }, true)
	return fl.forget(out, append(fl.declared(st), over))
}

// lenOnly tells if the range st over a value of type ty reads only its length, one time:
// for i := range s[1:] over a slice or an array. The body can then write the elements.
func lenOnly(st *ast.RangeStmt, ty types.Type) bool {
	switch ty.Underlying().(type) {
	case *types.Slice, *types.Array, *types.Pointer:
		return st.Value == nil || isBlank(st.Value)
	}
	return false
}

// clauses runs the clauses of a switch or a select. x is the value of a type
// switch with a variable.
func (fl *pairFlow) clauses(list []ast.Stmt, s shareState, label string, x ast.Expr) shareState {
	if s == nil {
		return nil
	}
	l := &pairLoop{label: label}
	fl.loops = append(fl.loops, l)
	var out, fall shareState
	hasDefault := false
	// The expressions of each clause can run before a later one.
	for _, c := range list {
		if cc, ok := c.(*ast.CaseClause); ok {
			fl.writes(cc, s)
			for _, e := range cc.List {
				s = fl.calls(e, s)
			}
		}
	}
	for _, c := range list {
		in := s.clone()
		var body []ast.Stmt
		var gone []*types.Var
		switch c := c.(type) {
		case *ast.CaseClause:
			hasDefault = hasDefault || c.List == nil
			body = c.Body
			if v, ok := fl.t.info.Implicits[c].(*types.Var); ok && x != nil {
				d := map[int]pairDest{0: {at: sharePlace{v: v}, strong: true}}
				val := shareVal{}
				if fl.holds(v.Type()) {
					val = fl.value(x).under(sumRes + "0")
				}
				in = fl.assign(in, d, val)
				gone = append(gone, v)
			}
		case *ast.CommClause:
			hasDefault = true // one of the clauses runs
			in = fl.stmt(c.Comm, in, "")
			body = c.Body
			if c.Comm != nil {
				gone = fl.declared(c.Comm)
			}
		}
		in, _ = in.join(fl.ids, fall)
		fall = nil
		end := fl.block(body, in)
		if n := len(body); n > 0 {
			if b, ok := body[n-1].(*ast.BranchStmt); ok && b.Tok == token.FALLTHROUGH {
				fall = fl.forget(end, gone)
				continue
			}
		}
		out, _ = out.join(fl.ids, fl.forget(end, gone))
	}
	if !hasDefault {
		out, _ = out.join(fl.ids, s)
	}
	fl.loops = fl.loops[:len(fl.loops)-1]
	out, _ = out.join(fl.ids, l.brk)
	return out
}

func (fl *pairFlow) branch(b *ast.BranchStmt, s shareState) {
	switch b.Tok {
	case token.GOTO:
		st, changed := fl.labels[b.Label.Name].join(fl.ids, s)
		fl.labels[b.Label.Name] = st
		fl.gotos = fl.gotos || changed
	case token.BREAK, token.CONTINUE:
		for i := len(fl.loops) - 1; i >= 0; i-- {
			l := fl.loops[i]
			if b.Tok == token.CONTINUE && !l.loop || b.Label != nil && b.Label.Name != l.label {
				continue
			}
			if b.Tok == token.CONTINUE {
				l.cont, _ = l.cont.join(fl.ids, s)
			} else {
				l.brk, _ = l.brk.join(fl.ids, s)
			}
			return
		}
	}
}

// calls gives the state after the calls in n that write their arguments: the
// memory behind the argument is not at the same place in it any more.
func (fl *pairFlow) calls(n ast.Node, s shareState) shareState {
	if s == nil || n == nil || noNode(n) {
		return s
	}
	count := 0
	ast.Inspect(n, func(n ast.Node) bool {
		if _, ok := n.(*ast.FuncLit); ok {
			return false
		}
		if _, ok := n.(*ast.BlockStmt); ok {
			return false
		}
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		ms, _, all := fl.argMoves(c)
		for _, a := range fl.t.inoutArgs(c) {
			p, ok := fl.writePlace(a)
			if !ok || !fl.holds(fl.typeAt(p)) {
				continue
			}
			for _, r := range s.sortedOf(p.v) {
				if r.a.v == r.b.v && comparablePaths(r.a.path, p.path) && comparablePaths(r.b.path, p.path) {
					// Two parts of the argument, as l.a and l.b. The call can cut one of
					// them, l.a = l.a[:n], and an append to it then writes the other.
					r.param = fl.onlyParam(r)
					r.aLong, r.bLong = true, true
					s.add(fl.ids, r)
				}
				for _, r := range []sharePair{r, r.flip()} {
					if r.a.v == p.v && comparablePaths(r.a.path, p.path) && (r.b.v != p.v || !comparablePaths(r.b.path, p.path)) {
						r.param = fl.onlyParam(r)
						if at, ok := fl.shifted(c, r.a, p); ok {
							r.a = at
							s.add(fl.ids, r)
							continue
						}
						places, moves := fl.readMoves(r.a, p)
						stays := false
						if !moves && all {
							// The summary has each part that the call moves. It does not have
							// s.b = s.b[:n], so the slices can have other lengths.
							places = afterMoves(ms, r.a)
							stays = len(places) == 1
						} else if !moves {
							places = []sharePlace{r.a}
							if len(r.a.path) > len(p.path) {
								places[0] = p
							}
						}
						r.exact, r.aLong, r.bLong = r.exact && stays, true, true
						for _, a := range places {
							r.a = a
							s.add(fl.ids, r)
						}
					}
				}
			}
		}
		if len(fl.t.inoutArgs(c)) > 0 {
			count++
			if !fl.isShift(c) {
				fl.moves(c, s)
			}
		}
		s = fl.stores(c, s)
		return true
	})
	// After the calls in the arguments of copy.
	ast.Inspect(n, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit, *ast.BlockStmt:
			return false
		case *ast.CallExpr:
			if isBuiltinCall(fl.t.info, n, "copy") && len(n.Args) == 2 {
				if fl.isShift(n) {
					fl.shiftPairs(s, n)
				} else {
					s = fl.copyElems(s, n)
				}
			}
		}
		return true
	})
	if st, ok := n.(ast.Stmt); ok && count > 1 {
		fl.writes(st, s) // a call can write what another call shared
	}
	return s
}

// shareMove says that a call can move the memory at from to the place to.
type shareMove struct {
	to, from sharePlace
	exact    bool
}

type moveKey struct {
	to, from sharePlaceKey
	exact    bool
}

func (m shareMove) key() moveKey { return moveKey{m.to.key(), m.from.key(), m.exact} }

// argMoves gives the moves that the call c makes in its arguments. known is false if the
// function has no summary. all tells if ms has each move: it is false for a move in an
// argument that is no place here, and for a trusted function, whose body can have moves that
// the flow does not follow.
func (fl *pairFlow) argMoves(c *ast.CallExpr) (ms []shareMove, known, all bool) {
	if info := fl.t.info; isBuiltinCall(info, c, "clear") || isBuiltinCall(info, c, "copy") && !elemsHold(fl.t.typeOf(c.Args[1])) {
		return nil, true, true // the elements get values with no memory
	}
	fn := fl.t.callee(c)
	if fn == nil {
		return nil, false, false
	}
	sig, _ := fn.Origin().Type().(*types.Signature)
	sum, known := fl.summary(c, fn.Origin(), sig)
	if !known {
		return nil, false, false
	}
	fd := fl.t.declOf(fn.Origin())
	all = fd != nil && !docHas(fd.Doc, "//lean:trusted")
	// Many leaves of an argument are of one place. Each move is here once: moves and afterMoves
	// give the places of a part as a set.
	have := map[moveKey]bool{}
	var args []shareVal
	for _, r := range sum.sorted() {
		if !isMove(r) || r.param && !fl.genericHolds(c) {
			continue
		}
		if r.a.path[0][:1] != sumTo {
			r = r.flip()
		}
		if args == nil {
			args = fl.args(c, sig)
		}
		_, num, _ := strings.Cut(r.a.path[0], "#")
		k, _ := strconv.Atoi(num)
		if k >= len(args) {
			all = false
			continue
		}
		tos, froms := args[k].part(r.a.path[1:]...).leaves, args[k].part(r.b.path[1:]...).leaves
		all = all && len(tos) > 0 && len(froms) > 0
		for _, to := range tos {
			for _, from := range froms {
				m := shareMove{to.src, from.src, r.exact && to.exact && from.exact && len(to.dst) == 0 && len(from.dst) == 0}
				if key := m.key(); !have[key] {
					have[key] = true
					ms = append(ms, m)
				}
			}
		}
	}
	return ms, true, all
}

// afterMoves gives the places where the memory at p can be after the moves ms: p is the
// first.
func afterMoves(ms []shareMove, p sharePlace) []sharePlace {
	out := []sharePlace{p}
	for _, m := range ms {
		if m.from.v != p.v || !comparablePaths(m.from.path, p.path) {
			continue
		}
		if m.exact && len(p.path) >= len(m.from.path) {
			out = append(out, m.to.at(p.path[len(m.from.path):]...))
		} else {
			out = append(out, m.to)
		}
	}
	return out
}

// moves adds to s the pairs of two parts of one argument after the call c, which
// writes the argument and can move the parts: func (t *T) pop() { t.xs = t.xs[1:] }
// (issue #963). The old pairs stay.
func (fl *pairFlow) moves(c *ast.CallExpr, s shareState) {
	ms, known, _ := fl.argMoves(c)
	if !known {
		for _, a := range fl.t.inoutArgs(c) {
			if p, ok := fl.writePlace(a); ok && fl.holds(fl.typeAt(p)) {
				ms = append(ms, shareMove{p, p, false})
			}
		}
	}
	seen := map[*types.Var]bool{}
	for _, m := range ms {
		if seen[m.from.v] {
			continue
		}
		seen[m.from.v] = true
		for _, r := range s.sortedOf(m.from.v) {
			if r.a.v != r.b.v {
				continue // calls has these
			}
			r.param = fl.onlyParam(r)
			as, bs := afterMoves(ms, r.a), afterMoves(ms, r.b)
			r.exact, r.aLong, r.bLong = false, true, true
			for i, a := range as {
				for j, b := range bs {
					if i+j > 0 {
						r.a, r.b = a, b
						s.add(fl.ids, r)
					}
				}
			}
		}
	}
}

// stores gives the state after the call c of a function that puts the memory
// of a parameter into another one, as Push of a Stack[T] does. The function
// itself is not translated if it does so for a type that holds memory
// (checkLeave), but it cannot know T.
func (fl *pairFlow) stores(c *ast.CallExpr, s shareState) shareState {
	fn := fl.t.callee(c)
	if fn == nil {
		return s
	}
	sig, _ := fn.Origin().Type().(*types.Signature)
	sum, ok := fl.summary(c, fn.Origin(), sig)
	if !ok {
		return s
	}
	var args []shareVal
	for _, r := range sum.sorted() {
		if r.a.path[0][0] == '#' || r.b.path[0][0] == '#' || isMove(r) || r.param && !fl.genericHolds(c) {
			continue // the results: see instance
		}
		if args == nil {
			args = fl.args(c, sig)
		}
		if r.a.path[0][0] != 'n' {
			r = r.flip()
		}
		part := func(p sharePlace) shareVal {
			_, num, _ := strings.Cut(p.path[0], "#")
			k, _ := strconv.Atoi(num)
			if k >= len(args) {
				return shareVal{}
			}
			return args[k].part(p.path[1:]...)
		}
		to, from := part(r.a), part(r.b).copied()
		for i := range from.leaves {
			l := &from.leaves[i]
			l.exact, l.text = l.exact && r.exact, ""
			l.dstLong, l.srcLong = l.dstLong || r.aLong, l.srcLong || r.bLong
		}
		from = from.unique()
		// Many leaves of an argument are of one place. Two are enough: they can be two elements
		// whose index is not known, and each of them gets the value (see unique).
		have := map[sharePlaceKey]int{}
		for _, l := range to.leaves {
			key := l.src.key()
			if have[key]++; have[key] > 2 {
				continue
			}
			// A place in an interface has no type here, and it can hold memory (#1708).
			if ty := fl.typeAt(l.src); ty != nil && !fl.holds(ty) {
				continue // Push of a Stack[int]
			}
			d := map[int]pairDest{0: {at: l.src}}
			s = fl.assign(s, d, from.under(sumRes+"0"))
			fl.checkGlobals(s, d, c)
			fl.checkReadStores(s, d, c)
		}
	}
	return s
}

func noNode(n ast.Node) bool {
	switch n := n.(type) {
	case ast.Expr:
		return n == nil
	case *ast.BlockStmt:
		return n == nil
	}
	return false
}

// leave records the pairs of the results and the parameters at a return, or
// at the end of the body.
func (fl *pairFlow) leave(s shareState, at ast.Node, results []ast.Expr) {
	if s == nil {
		return
	}
	dests := map[int]pairDest{}
	for i, r := range fl.results {
		dests[i] = pairDest{at: sharePlace{v: r}, strong: true}
	}
	var v shareVal
	switch {
	case len(results) == 0:
		for i, r := range fl.named {
			if r != nil && fl.holds(r.Type()) {
				v.leaves = append(v.leaves, shareLeaf{dst: []string{sumRes + strconv.Itoa(i)}, src: sharePlace{v: r}, exact: true})
			}
		}
	case len(results) == len(fl.results):
		for i, r := range results {
			if fl.holds(fl.results[i].Type()) {
				v.add(fl.value(r).under(sumRes + strconv.Itoa(i)))
			}
		}
	case len(results) == 1:
		v = fl.value(results[0])
	}
	s = fl.assign(s, dests, v)
	if m := fl.t.moveOf(fl.body); m != nil && (at == ast.Node(fl.body) || at.Pos() > m.def.End()) {
		s = m.returnedPairs(fl.ids, s)
	}
	res := map[*types.Var]int{}
	for i, r := range fl.results {
		res[r] = i
	}
	param := map[*types.Var]int{}
	for i, p := range fl.params {
		if fl.inout[p] {
			param[p] = i
			if k := fl.kept[p]; k != nil {
				param[k] = i
			}
		}
	}
	name := func(v *types.Var) (string, bool) {
		if i, ok := res[v]; ok {
			return sumRes + strconv.Itoa(i), true
		}
		if i, ok := fl.ghostOf[v]; ok {
			return sumOld + "#" + strconv.Itoa(i), true
		}
		if i, ok := param[v]; ok {
			return sumNew + "#" + strconv.Itoa(i), true
		}
		return "", false
	}
	named := func(p *sharePair) bool {
		_, okA := name(p.a.v)
		_, okB := name(p.b.v)
		return okA && okB
	}
	for _, r := range s.sortedIf(named) {
		a, _ := name(r.a.v)
		b, _ := name(r.b.v)
		own := func(x, y *types.Var) bool { // a parameter, and its old value
			g, ok := fl.ghostOf[x]
			return ok && fl.params[g] == fl.paramOf(y)
		}
		r.param = fl.onlyParam(r)
		if a[0] == '#' || b[0] == '#' || (a[0] == 'n' || b[0] == 'n') && !own(r.a.v, r.b.v) && !own(r.b.v, r.a.v) {
			r.a, r.b = sharePlace{path: joinPath([]string{a}, r.a.path)}, sharePlace{path: joinPath([]string{b}, r.b.path)}
			fl.sum.add(fl.sumIDs, r)
		} else if (a[0] == 'n' || b[0] == 'n') && !(r.exact && samePath(r.a.path, r.b.path)) {
			if a[0] != 'n' {
				r, a, b = r.flip(), b, a
			}
			r.a, r.b = sharePlace{path: joinPath([]string{sumTo + a[1:]}, r.a.path)}, sharePlace{path: joinPath([]string{sumFrom + b[1:]}, r.b.path)}
			fl.sum.add(fl.sumIDs, r)
		}
	}
	fl.sum = fl.sum.bound(fl.sumIDs, 1) // the first step is the result or the parameter
	fl.checkLeave(s, at)
}

// addHidden adds to the summary of a trusted function what its body can do in a
// way that the flow does not follow: each result can have the memory of each
// parameter that bodyFlow does not keep out of the results.
func (fl *pairFlow) addHidden(fd *ast.FuncDecl, fn *types.Func) {
	if !docHas(fd.Doc, "//lean:trusted") {
		return
	}
	t := fl.t
	// The flow does not follow a bytes.Reader through a pointer to a result (p := &r; *p = x).
	follow := t.pairsFollow(fd.Body, map[*ast.BlockStmt]bool{})
	if follow && !t.usesReader(fd.Body) {
		return
	}
	res := func(i int) sharePlace { return sharePlace{path: []string{sumRes + strconv.Itoa(i)}} }
	for i, r := range fl.results {
		if !fl.holds(r.Type()) || isError(r.Type()) || follow && !t.holdsBytesReader(r.Type()) {
			continue
		}
		for k, p := range fl.params {
			if !fl.holds(p.Type()) || t.paramUse(fn, k)&(usedResult|usedHidden|usedKeep) == 0 {
				continue
			}
			for _, name := range []string{sumOld, sumNew} {
				if name == sumOld || fl.inout[p] {
					fl.sum.add(fl.sumIDs, sharePair{a: res(i), b: sharePlace{path: []string{name + "#" + strconv.Itoa(k)}}, aLong: true, bLong: true})
				}
			}
		}
		// Two results, or two parts of one, can have the same memory.
		for j, q := range fl.results[:i] {
			if fl.holds(q.Type()) && t.memPlaces(types.NewPointer(r.Type())).takes(t.memPlaces(types.NewPointer(q.Type()))) {
				fl.sum.add(fl.sumIDs, sharePair{a: res(i), b: res(j), aLong: true, bLong: true})
			}
		}
		parts := t.sharedParts(r.Type(), nil, 3)
		for n, x := range parts {
			for _, y := range parts[:n+1] {
				if !t.partsShare(x, y) {
					continue
				}
				fl.sum.add(fl.sumIDs, sharePair{a: res(i).at(x.path...), b: res(i).at(y.path...), aLong: true, bLong: true})
			}
		}
	}
}

// sharedPart is a place in a value that can hold memory. cut: the part stands
// for all places below it too.
type sharedPart struct {
	path []string
	ty   types.Type
	cut  bool
}

// partsShare tells if x and y, two parts of one value, can have the same
// memory. A cut part can also have it twice (two fields of a struct).
func (t *translator) partsShare(x, y sharedPart) bool {
	if x.cut || y.cut {
		// The places of a value of type ty, with the value itself.
		below := func(ty types.Type) memShape { return t.memPlaces(types.NewPointer(ty)) }
		if samePath(x.path, y.path) {
			return below(x.ty).selfShares()
		}
		return below(x.ty).takes(below(y.ty)) || below(y.ty).takes(below(x.ty))
	}
	return !samePath(x.path, y.path) && (pointsInto(x.ty, y.ty) || pointsInto(y.ty, x.ty))
}

// sharedParts gives the places of a value of type ty that are at most depth
// steps from it. A place at that depth is cut, and so is one whose type does
// not say what is below it.
func (t *translator) sharedParts(ty types.Type, path []string, depth int) (out []sharedPart) {
	if !mayHold(ty) {
		return nil
	}
	if depth == 0 {
		return []sharedPart{{path, ty, true}}
	}
	step := func(s string, ty types.Type) {
		out = append(out, t.sharedParts(ty, joinPath(path, []string{s}), depth-1)...)
	}
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		for i := range u.NumFields() {
			step("."+u.Field(i).Name(), u.Field(i).Type())
		}
	case *types.Array:
		step("a[]", u.Elem())
	case *types.Pointer:
		out = append(out, sharedPart{path, ty, false})
		step("*", u.Elem())
	case *types.Slice:
		out = append(out, sharedPart{path, ty, false})
		step("s[]", u.Elem())
	case *types.Map:
		out = append(out, sharedPart{path, ty, false})
		step("s[]", u.Elem())
	default:
		out = append(out, sharedPart{path, ty, true})
	}
	return out
}

// sumFuncOf gives the function fn of the program and the translator of its
// package, or nil if go2lean does not have its body.
func (t *translator) sumFuncOf(fn *types.Func) (*translator, *sumFunc) {
	fn = fn.Origin()
	if !t.isDep(fn.Pkg()) {
		return t, t.shareSums.byFn[fn]
	}
	t.depInOut(fn) // analyses the package
	ss := t.opts.depPairs[fn.Pkg().Path()]
	if ss == nil {
		return nil, nil
	}
	return ss.t, ss.byKey[funcKey(fn)]
}

// pairsFollow tells if a body, and those of the functions of the program that
// it calls, have only code whose memory the flow follows: no unsafe.Pointer,
// channel, function value, defer or go, no call of a method of an interface,
// and no call that can put the memory of one argument in another where go2lean
// does not see it.
func (t *translator) pairsFollow(body *ast.BlockStmt, seen map[*ast.BlockStmt]bool) bool {
	if seen[body] {
		return true
	}
	seen[body] = true
	follows := true
	names := map[ast.Expr]bool{} // the names of the functions that body calls
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.DeferStmt, *ast.GoStmt:
			follows = false
		case *ast.CallExpr:
			fn := t.callee(n)
			if fn == nil {
				break // a conversion, a builtin, or a function value (below)
			}
			for e := n.Fun; e != nil; {
				names[e] = true
				switch x := e.(type) {
				case *ast.ParenExpr:
					e = x.X
				case *ast.IndexExpr:
					e = x.X
				case *ast.IndexListExpr:
					e = x.X
				case *ast.SelectorExpr:
					e = x.Sel
				default:
					e = nil
				}
			}
			if in, f := t.sumFuncOf(fn); f != nil {
				follows = follows && in.pairsFollow(f.fd.Body, seen)
			} else if r := fn.Type().(*types.Signature).Recv(); r != nil && t.isProgramFunc(fn) && types.IsInterface(r.Type()) {
				follows = false // a method of an interface: it can be any method
			} else if fn.Pkg() != nil && !putsNone(fn) {
				held := 0
				if sel, ok := ast.Unparen(n.Fun).(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil {
					held++
				}
				for _, a := range n.Args {
					if ty := t.typeOf(a); ty != nil && mayHold(ty) {
						held++
					}
				}
				follows = follows && held < 2
			}
		}
		if e, ok := n.(ast.Expr); ok && !names[e] && !t.info.Types[e].IsType() && !t.info.Types[e].IsBuiltin() {
			if ty := t.typeOf(e); ty != nil {
				switch u := ty.Underlying().(type) {
				case *types.Chan, *types.Signature:
					follows = false
				case *types.Basic:
					follows = follows && u.Kind() != types.UnsafePointer
				}
			}
		}
		return follows
	})
	return follows
}

// putsNone tells if fn is a function of the standard library that keeps none of
// its arguments, and calls no method that can.
func putsNone(fn *types.Func) bool {
	r, ok := stdReadsOf(fn)
	return ok && r.from == 0 && r.to == 0 && r.calls == nil && fn.Type().(*types.Signature).Recv() == nil
}

// findShareSums computes shareSums, the summary of each function of the
// package.
func (t *translator) findShareSums() {
	t.shareSums = t.newShareSums()
	for _, f := range t.shareSums.funcs {
		t.shareSums.need(f)
	}
}

// shareSums has the summaries of the functions of a package, computed when
// something needs them: a program calls few of the functions of a large
// dependency (issue #934).
//
// The summaries are a fixed point over the calls of the functions: a round runs
// the functions in the order of the files, those that use a summary that the
// round before changed, until none changes. A summary keeps what an early round
// found with a summary that was not complete, so what a function gets depends
// on the rounds of the functions that it calls. To get the same result in each
// case, whatever is needed first, a function keeps the summary that it had
// after each round: the functions that call each other run as one group, after
// the functions that the group calls, and see in each round what those had
// then.
type shareSums struct {
	t     *translator
	funcs []*sumFunc // in the order of the files
	byFn  map[*types.Func]*sumFunc
	byKey map[string]*sumFunc
	// group is the group that runs, and missed tells that a function of it
	// used one that calls does not have.
	group  map[*sumFunc]bool
	missed bool
	round  int      // of the group that runs
	cur    *sumFunc // the function of the group that runs
	runs   int      // the bodies that ran, for the tests
}

// sumFunc is a function of a shareSums.
type sumFunc struct {
	fd    *ast.FuncDecl
	fn    *types.Func
	pos   int // in shareSums.funcs
	calls []*sumFunc
	uses  map[*types.Func]bool // of the last run
	ids   *shareIDs
	sums  []roundSum
	done  bool
}

// roundSum is the summary that a function has after a round that changed it.
type roundSum struct {
	round int
	sum   shareState
	use   shareState // sum for the calls: without the pairs in another pair
}

// last gives the last change of the summary of f.
func (f *sumFunc) last() roundSum {
	if len(f.sums) == 0 {
		return roundSum{sum: newShareState(), use: newShareState()}
	}
	return f.sums[len(f.sums)-1]
}

// changedIn tells if the round changed the summary of f.
func (f *sumFunc) changedIn(round int) bool {
	return slices.ContainsFunc(f.sums, func(r roundSum) bool { return r.round == round })
}

func (t *translator) newShareSums() *shareSums {
	ss := &shareSums{t: t, byFn: map[*types.Func]*sumFunc{}, byKey: map[string]*sumFunc{}}
	for _, file := range t.files {
		for _, d := range file.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil {
				if fn, ok := t.info.Defs[fd.Name].(*types.Func); ok {
					f := &sumFunc{fd: fd, fn: fn, pos: len(ss.funcs)}
					ss.funcs = append(ss.funcs, f)
					ss.byFn[fn] = f
					ss.byKey[funcKey(fn)] = f
				}
			}
		}
	}
	return ss
}

// of gives the summary of fn, or false if fn has no body.
func (ss *shareSums) of(fn *types.Func) (shareState, bool) {
	return ss.get(ss.byFn[fn])
}

// ofKey is of for the function with a funcKey. ss can be nil: a package that
// go2lean cannot read.
func (ss *shareSums) ofKey(key string) (shareState, bool) {
	if ss == nil {
		return nil, false
	}
	return ss.get(ss.byKey[key])
}

func (ss *shareSums) get(f *sumFunc) (shareState, bool) {
	switch {
	case f == nil:
		return nil, false
	case ss.group == nil:
		ss.need(f)
		return f.last().use, true
	case !f.done && !ss.group[f]:
		ss.missed = true
	}
	// What f has when the function cur runs in this round.
	for i := len(f.sums) - 1; i >= 0; i-- {
		if r := f.sums[i]; r.round < ss.round || r.round == ss.round && f.pos < ss.cur.pos {
			return r.use, true
		}
	}
	return newShareState(), true
}

// need computes the summary of f, and those of the functions that it calls.
func (ss *shareSums) need(f *sumFunc) {
	for !f.done {
		ss.missed = false
		// The strongly connected components of the calls, by the algorithm of
		// Tarjan: a group comes after the groups that it calls.
		index, low, on := map[*sumFunc]int{}, map[*sumFunc]int{}, map[*sumFunc]bool{}
		var stack []*sumFunc
		var visit func(f *sumFunc)
		visit = func(f *sumFunc) {
			index[f] = len(index) + 1
			low[f] = index[f]
			stack = append(stack, f)
			on[f] = true
			for _, g := range ss.callsOf(f) {
				if g.done {
					continue
				}
				if index[g] == 0 {
					visit(g)
					low[f] = min(low[f], low[g])
				} else if on[g] {
					low[f] = min(low[f], index[g])
				}
				if ss.missed {
					return
				}
			}
			if low[f] == index[f] {
				i := slices.Index(stack, f)
				group := slices.Clone(stack[i:])
				stack = stack[:i]
				for _, g := range group {
					on[g] = false
				}
				ss.run(group)
			}
		}
		visit(f)
	}
}

// callsOf gives the functions of the package that the body of f names, or that
// it calls through an interface.
func (ss *shareSums) callsOf(f *sumFunc) []*sumFunc {
	if f.calls != nil {
		return f.calls
	}
	f.calls = []*sumFunc{}
	add := func(fn *types.Func) {
		if g := ss.byFn[fn.Origin()]; g != nil && !slices.Contains(f.calls, g) {
			f.calls = append(f.calls, g)
		}
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.Ident:
			if fn, ok := ss.t.info.Uses[n].(*types.Func); ok {
				add(fn)
			}
		case *ast.CallExpr:
			for _, m := range ss.t.implMethods(n) {
				add(m)
			}
		}
		return true
	})
	return f.calls
}

// run computes the summaries of the functions of a group; the other functions
// that they call are done. If a function uses one that is not in its calls, run
// adds it there and sets missed.
func (ss *shareSums) run(group []*sumFunc) {
	slices.SortFunc(group, func(f, g *sumFunc) int { return f.pos - g.pos })
	ss.group = map[*sumFunc]bool{}
	for _, f := range group {
		ss.group[f] = true
		f.sums, f.ids, f.uses = nil, newShareIDs(), nil
	}
	defer func() { ss.group, ss.cur = nil, nil }()
	t := ss.t
	for ss.round = 1; ; ss.round++ {
		more := false // the round or a later one changed a summary that the group uses
		for _, f := range group {
			run := ss.round == 1
			for fn := range f.uses {
				if g := ss.byFn[fn]; g != nil {
					run = run || g.changedIn(ss.round-1)
				}
			}
			if run {
				ss.cur = f
				fl := t.newPairFlow(f.fd.Body, f.fn.Type().(*types.Signature), f.fd.Type, t.inout[f.fn])
				fl.run(nil)
				fl.addHidden(f.fd, f.fn)
				ss.runs++
				f.uses = fl.used
				if ss.missed {
					for fn := range f.uses {
						if g := ss.byFn[fn]; g != nil && !slices.Contains(f.calls, g) {
							f.calls = append(f.calls, g)
						}
					}
					return
				}
				steps := f.ids.steps
				sum, changed := f.last().sum.clone().join(f.ids, fl.sum)
				sum = sum.bound(f.ids, 1)
				if changed || f.ids.steps != steps {
					f.sums = append(f.sums, roundSum{ss.round, sum, sum.reduced()})
				}
			}
			more = more || f.last().round >= ss.round
		}
		for _, f := range group {
			for fn := range f.uses {
				if g := ss.byFn[fn]; g != nil {
					more = more || g.last().round >= ss.round
				}
			}
		}
		if !more {
			break
		}
	}
	for _, f := range group {
		f.done = true
	}
}

// selfShares gives two results of a function with the summary sum, or two
// parts of one, that share memory.
func selfShares(sum shareState) (a, b int, ok bool) {
	for _, r := range sum.sorted() {
		x, y := r.a.path[0], r.b.path[0]
		if x[0] == '#' && y[0] == '#' {
			a, _ = strconv.Atoi(x[1:])
			b, _ = strconv.Atoi(y[1:])
			if a > b {
				a, b = b, a
			}
			return a, b, true
		}
	}
	return 0, 0, false
}

// globalPairs gives the pairs of the variables of the package after their
// declarations, in the order that Go initialises them.
func (t *translator) globalPairs() shareState {
	if t.pkgPairs != nil {
		return t.pkgPairs
	}
	t.pkgPairs = newShareState()
	fl := t.newPairFlow(&ast.BlockStmt{}, types.NewSignatureType(nil, nil, nil, nil, nil, false), nil, nil)
	s := newShareState()
	for _, init := range t.info.InitOrder {
		dests := map[int]pairDest{}
		for i, v := range init.Lhs {
			dests[i] = pairDest{at: sharePlace{v: v}, strong: true}
		}
		v := fl.value(init.Rhs)
		if len(init.Lhs) == 1 {
			v = v.under(sumRes + "0")
		}
		s = fl.assign(s, dests, v)
	}
	t.pkgPairs = s
	return s
}
