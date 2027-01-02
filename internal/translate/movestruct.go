package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
)

// A parameter that moves into a local struct (issue #1985).
//
//	func (t *table) Compress(src, dst []byte) int {
//		h := ctx{t: t, src: src, dst: dst}
//		if t.opt == nil {
//			t.opt = make([]int, 8)
//		}
//		return h.run() // writes h.t.hash and h.dst
//	}
//
// In Go, h.t and t are one pointer, and h.dst and dst are one slice, as long as h.t and
// h.dst get no new value. In the model a struct has its own copy, so the parameter moves:
// each use of t after the literal becomes h.t (moveParams), and where the function gives
// the caller the value of t, it gives h.t. The checks of shared memory follow the move:
// the literal is no second name, and the pairs of h.t at a return are those of t.
//
// moveParams moves a parameter only if h is the only other name for its memory, and no
// one else gets one:
//
//   - the literal is a statement of the body itself, in a function with no defer, goto or
//     function literal that uses h or the parameter, so that each statement after it runs
//     after it;
//   - h and the parameter are used only as a place that is read or written, as h.t.n, or as
//     an argument of a call that does not keep it and gives no result with its memory
//     (movedUse);
//   - no code gives h, h.t or the parameter a new value: not the function, and no call
//     that gets h (callAssigns, by the type of the place).
//
// The function writes the parameter if code that it can run uses the field for more than a
// read (writesField). Else the function only reads it, as src above.

// structMove is the move of parameters into a local struct in one body.
type structMove struct {
	def    *ast.AssignStmt // h := T{…}
	h      *types.Var
	params []movedParam
}

// movedParam is a parameter that moves, its element in the literal, the field that gets
// it, and the place h.field.
type movedParam struct {
	p     *types.Var
	elem  ast.Expr
	field *types.Var
	place *ast.SelectorExpr
}

// moveOf gives the move in the body, or nil.
func (t *translator) moveOf(body *ast.BlockStmt) *structMove { return t.moves[body] }

// isMoved tells if e is the element of a literal that takes a parameter which moves.
func (t *translator) isMoved(e ast.Expr) bool {
	for _, m := range t.moves {
		if slices.ContainsFunc(m.params, func(p movedParam) bool { return p.elem == e }) {
			return true
		}
	}
	return false
}

// moveParams finds the moves in the functions of the package and rewrites the uses. It
// runs at the end of rewriteAliases.
func (t *translator) moveParams(funcs []*ast.FuncDecl) {
	found := map[*ast.FuncDecl]*structMove{}
	for _, fd := range funcs {
		if m := t.findMove(fd); m != nil {
			found[fd] = m
		}
	}
	if len(found) == 0 {
		return
	}
	t.findInOut(funcs)
	for _, fd := range funcs {
		if m := found[fd]; m != nil && !t.newAliasCtx(fd).canMove(m) {
			delete(found, fd)
		}
	}
	for fd, m := range found {
		f := t.newAliasCtx(fd)
		s := f.facts()
		for _, p := range m.params {
			for _, u := range s.uses[p.p] {
				if u.Pos() > m.def.End() {
					replaceExpr(s.parent[u], u, t.clonePlace(p.place, u, nil))
				}
			}
		}
		if t.moves == nil {
			t.moves = map[*ast.BlockStmt]*structMove{}
		}
		t.moves[fd.Body] = m
	}
	// These facts are of the bodies before the rewrite.
	t.sums, t.resShares, t.growth, t.deepOut = nil, nil, nil, nil
}

// findMove gives the first statement h := T{…} of the body that takes a slice, a map or a
// pointer parameter, or nil.
func (t *translator) findMove(fd *ast.FuncDecl) *structMove {
	fn, _ := t.info.Defs[fd.Name].(*types.Func)
	if fn == nil || fd.Body == nil || docHas(fd.Doc, "//lean:trusted") {
		return nil
	}
	params := allParams(fn.Type().(*types.Signature))
	for _, st := range fd.Body.List {
		as, ok := st.(*ast.AssignStmt)
		if !ok || as.Tok != token.DEFINE || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			continue
		}
		cl, ok := ast.Unparen(as.Rhs[0]).(*ast.CompositeLit)
		id, ok2 := as.Lhs[0].(*ast.Ident)
		if !ok || !ok2 {
			continue
		}
		h, _ := t.info.Defs[id].(*types.Var)
		st, ok := t.typeOf(cl).Underlying().(*types.Struct)
		if !ok || h == nil || hasParamIn(h.Type()) {
			continue
		}
		m := &structMove{def: as, h: h}
		for i, e := range cl.Elts {
			var fld *types.Var
			if kv, ok := e.(*ast.KeyValueExpr); ok {
				fld, _ = t.info.Uses[kv.Key.(*ast.Ident)].(*types.Var)
				e = kv.Value
			} else {
				fld = st.Field(i)
			}
			x, ok := ast.Unparen(e).(*ast.Ident)
			if !ok || fld == nil {
				continue
			}
			p, _ := t.info.Uses[x].(*types.Var)
			if p == nil || !slices.Contains(params, p) || isHeapPtr(p.Type()) || !isRefType(p.Type()) || !types.Identical(p.Type(), fld.Type()) {
				continue
			}
			m.params = append(m.params, movedParam{p: p, elem: e, field: fld, place: t.fieldPlace(as, id, fld)})
		}
		if len(m.params) > 0 {
			return m
		}
	}
	return nil
}

// fieldPlace makes the expression h.fld after the statement def, which declares h. It is
// nil if the code there cannot name the field.
func (t *translator) fieldPlace(def *ast.AssignStmt, h *ast.Ident, fld *types.Var) *ast.SelectorExpr {
	sel := &ast.SelectorExpr{X: &ast.Ident{Name: h.Name, NamePos: h.Pos()}, Sel: &ast.Ident{Name: fld.Name(), NamePos: h.Pos()}}
	info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Uses: map[*ast.Ident]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{}}
	if err := types.CheckExpr(t.fset, t.pkg, def.End(), sel, info); err != nil || info.Uses[sel.Sel] != fld || info.Uses[sel.X.(*ast.Ident)] != t.info.Defs[h] {
		return nil
	}
	maps.Copy(t.info.Types, info.Types)
	maps.Copy(t.info.Uses, info.Uses)
	maps.Copy(t.info.Selections, info.Selections)
	return sel
}

// canMove tells if the parameters of m are only in the struct after the literal, and no
// other name for their memory is made (see above).
func (f *funcCtx) canMove(m *structMove) bool {
	s := f.facts()
	writes := f.writesPointer()
	writesSlice, writesArray := f.writesSliceOrArrayMem()
	if !writes && !writesSlice && !writesArray {
		return false // the checks of copies accept a function that only reads
	}
	ok := !hasGoto(f.fd.Body)
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n.(type) {
		case *ast.DeferStmt, *ast.GoStmt:
			ok = false
		}
		return ok
	})
	for i, p := range m.params {
		if p.place == nil || slices.ContainsFunc(m.params[:i], func(q movedParam) bool { return q.p == p.p }) {
			return false
		}
		for _, u := range s.uses[p.p] {
			ok = ok && (ast.Unparen(p.elem) == u || f.movedUse(m, u))
		}
	}
	for _, u := range s.uses[m.h] {
		ok = ok && f.movedUse(m, u)
	}
	return ok
}

// movedUse tells if the use u of the struct of m or of one of its parameters only reads or
// writes a place, and makes no other name for the memory: u.f = v, x := u.n, len(u.b),
// g(u.b[i:]), u.run(), g(&u).
func (f *funcCtx) movedUse(m *structMove, u *ast.Ident) bool {
	t, s := f.t, f.facts()
	if s.inLit[u] {
		return false
	}
	// whole tells if e is the struct, a field that took a parameter, or a parameter: no
	// statement gives it a new value.
	whole := func(e ast.Expr) bool {
		if e == u {
			return true
		}
		sel, ok := e.(*ast.SelectorExpr)
		return ok && ast.Unparen(sel.X) == u && t.info.Uses[u] == m.h && slices.ContainsFunc(m.params, func(p movedParam) bool { return t.info.Uses[sel.Sel] == p.field })
	}
	e := ast.Expr(u)
	for {
		switch p := f.parentOf(e).(type) {
		case *ast.SelectorExpr:
			sel := t.info.Selections[p]
			if sel == nil {
				return false
			}
			if sel.Kind() != types.FieldVal {
				call, ok := f.parentOf(p).(*ast.CallExpr)
				return ok && ast.Unparen(call.Fun) == p && f.movedCall(m, call, e, t.info.Uses[u] == m.h && e == u)
			}
			e = p
			continue
		case *ast.IndexExpr:
			if ast.Unparen(p.X) == e {
				e = p
				continue
			}
		case *ast.SliceExpr:
			if ast.Unparen(p.X) == e {
				e = p
				continue
			}
		case *ast.StarExpr:
			e = p
			continue
		case *ast.UnaryExpr:
			if p.Op == token.AND {
				if call, ok := f.parentOf(p).(*ast.CallExpr); ok && ast.Unparen(call.Fun) != p {
					return (e == u || !whole(e)) && f.movedCall(m, call, p, t.info.Uses[u] == m.h && e == u)
				}
				return false
			}
		case *ast.AssignStmt:
			if slices.ContainsFunc(p.Lhs, func(l ast.Expr) bool { return ast.Unparen(l) == e }) {
				return !whole(e)
			}
			if i := slices.IndexFunc(p.Rhs, func(r ast.Expr) bool { return ast.Unparen(r) == e }); i >= 0 && len(p.Lhs) == len(p.Rhs) && isBlank(p.Lhs[i]) {
				return true // the read of a place by rewriteAliases
			}
		case *ast.IncDecStmt:
			return true
		case *ast.RangeStmt:
			if ast.Unparen(p.X) != e {
				return !whole(e) // the key or the value
			}
			switch ty := t.typeOf(e).Underlying().(type) {
			case *types.Slice:
				return p.Value == nil || !mayHold(ty.Elem())
			case *types.Array:
				return p.Value == nil || !mayHold(ty.Elem())
			}
			return false
		case *ast.BinaryExpr:
			if isNil(t.info, p.X) || isNil(t.info, p.Y) {
				return true
			}
		case *ast.CallExpr:
			if t.info.Types[p.Fun].IsType() {
				return !mayHold(t.typeOf(p)) // string(u.b)
			}
			if mayHold(t.typeOf(e)) {
				return f.movedCall(m, p, e, false)
			}
		}
		// A value with no memory of another one.
		return !mayHold(t.typeOf(e))
	}
}

// movedCall tells if the call makes no other name for the memory of its argument or
// receiver e. inStruct: e is the struct of m or its address.
func (f *funcCtx) movedCall(m *structMove, call *ast.CallExpr, e ast.Expr, inStruct bool) bool {
	t := f.t
	for _, name := range []string{"len", "cap", "copy", "clear", "delete"} {
		if isBuiltinCall(t.info, call, name) {
			return true
		}
	}
	if isBuiltinCall(t.info, call, "append") {
		if as, ok := f.parentOf(call).(*ast.AssignStmt); ok && ast.Unparen(call.Args[0]) == e && len(as.Lhs) == 1 && as.Tok == token.ASSIGN {
			// u.b = append(u.b, x): the result has no other name.
			return !hasCall(t.info, e) && types.ExprString(ast.Unparen(as.Lhs[0])) == types.ExprString(e)
		}
		// append(b, u.src...) copies the elements.
		sl, ok := t.typeOf(e).Underlying().(*types.Slice)
		return ok && call.Ellipsis.IsValid() && ast.Unparen(call.Args[0]) != e && !mayHold(sl.Elem())
	}
	fn := t.callee(call)
	if fn == nil {
		return false
	}
	if inStruct {
		if _, ptr := e.(*ast.UnaryExpr); !ptr && !slices.Contains(t.pointerReceivers(call), e) {
			return false // the call gets a copy of the struct
		}
		for _, p := range m.params {
			if t.callAssigns(fn, p.field.Type()) {
				return false
			}
		}
		return t.declOf(fn) != nil && !t.callKeeps(call, e)
	}
	if fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
		return !t.callKeeps(call, e)
	}
	// A function of a library that has the memory only during the call.
	if fn.Pkg() == nil || !slices.Contains(quietPackages, fn.Pkg().Path()) {
		return false
	}
	for r := range fn.Type().(*types.Signature).Results().Variables() {
		if mayHold(r.Type()) {
			return false
		}
	}
	r := fn.Type().(*types.Signature).Recv()
	return r == nil || !mayHold(r.Type())
}

// pointerReceivers gives the receiver of a call of a method with a pointer receiver.
func (t *translator) pointerReceivers(call *ast.CallExpr) []ast.Expr {
	sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	if s := t.info.Selections[sel]; s == nil || s.Kind() != types.MethodVal || !isPointerType(s.Obj().Type().(*types.Signature).Recv().Type()) {
		return nil
	}
	return []ast.Expr{ast.Unparen(sel.X)}
}

// movedWrites adds to written the parameters of fd that move and whose memory the function
// can write through the struct.
func (t *translator) movedWrites(fd *ast.FuncDecl, written map[types.Object]bool) {
	m := t.moveOf(fd.Body)
	if m == nil {
		return
	}
	for _, p := range m.params {
		written[p.p] = written[p.p] || t.writesField(t.funcObj(fd), m.h.Type(), p.field)
	}
}

// writesField tells if code that fn can run uses the field fld of the struct type ty for
// more than a read of its memory. It goes by the field and not by the variable, so it does
// not matter how the code gets to the struct. A use that it does not know is a write.
func (t *translator) writesField(fn *types.Func, ty types.Type, fld *types.Var) bool {
	if fld.Embedded() {
		return true // x.f can go through it with no name
	}
	seen := map[*types.Func]bool{}
	var visit func(fn *types.Func) bool
	visit = func(fn *types.Func) bool {
		if fn = fn.Origin(); seen[fn] {
			return false
		}
		seen[fn] = true
		fd := t.declOf(fn)
		if fd == nil || fd.Body == nil || docHas(fd.Doc, "//lean:trusted") {
			sig := fn.Type().(*types.Signature)
			for _, p := range allParams(sig) {
				if holdsInline(p.Type(), ty) || leadsTo(p.Type(), ty, nil) {
					return true
				}
			}
			return false
		}
		r := &fieldReads{t: t, parent: map[ast.Node]ast.Node{}, seen: map[types.Object]bool{}, body: fd.Body}
		r.parents()
		found := false
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.SelectorExpr:
				if v, ok := t.info.Uses[n.Sel].(*types.Var); ok && v.Origin() == fld.Origin() {
					found = found || !r.onlyReads(n)
				}
			case *ast.CallExpr:
				if t.info.Types[n.Fun].IsType() && len(n.Args) == 1 {
					// A conversion to a struct type with other fields.
					x := t.typeOf(n.Args[0])
					found = found || x != nil && (holdsInline(x, ty) || isPointerType(x) && leadsTo(x, ty, nil))
				}
			case *ast.Ident:
				if o, ok := t.info.Uses[n].(*types.Func); ok {
					r := o.Type().(*types.Signature).Recv()
					found = found || r != nil && types.IsInterface(r.Type()) || visit(o)
				}
			}
			return !found
		})
		return found
	}
	return visit(fn)
}

// fieldReads looks at the uses of a slice, a map or a pointer in one body.
type fieldReads struct {
	t      *translator
	body   *ast.BlockStmt
	parent map[ast.Node]ast.Node
	seen   map[types.Object]bool // the local copies that it looked at
}

func (r *fieldReads) parents() {
	var stack []ast.Node
	ast.Inspect(r.body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if len(stack) > 0 {
			r.parent[n] = stack[len(stack)-1]
		}
		stack = append(stack, n)
		return true
	})
}

// onlyReads tells if the use e of a value only reads its memory, and gives it to no code
// that can write it or that can keep it for later.
func (r *fieldReads) onlyReads(e ast.Expr) bool {
	t := r.t
	for {
		holds := mayHold(t.typeOf(e))
		switch p := r.parent[e].(type) {
		case *ast.ParenExpr:
			e = p
			continue
		case *ast.SelectorExpr:
			if sel := t.info.Selections[p]; sel == nil || sel.Kind() != types.FieldVal {
				call, ok := r.parent[p].(*ast.CallExpr)
				return ok && call.Fun == p && r.onlyReadsCall(call, e)
			}
			e = p
			continue
		case *ast.IndexExpr:
			if p.X == e {
				e = p
				continue
			}
			return !holds
		case *ast.SliceExpr:
			if p.X == e {
				e = p
				continue
			}
			return !holds
		case *ast.StarExpr:
			e = p
			continue
		case *ast.UnaryExpr:
			return p.Op != token.AND
		case *ast.IncDecStmt:
			return false
		case *ast.AssignStmt:
			if slices.Contains(p.Lhs, e) {
				return false
			}
			if !holds {
				return true
			}
			i := slices.Index(p.Rhs, e)
			return len(p.Lhs) == len(p.Rhs) && r.copyReads(p.Lhs[i])
		case *ast.ValueSpec:
			i := slices.Index(p.Values, e)
			return !holds || i >= 0 && len(p.Names) == len(p.Values) && r.copyReads(p.Names[i])
		case *ast.RangeStmt:
			if p.X != e {
				return false // the key or the value
			}
			switch ty := t.typeOf(e).Underlying().(type) {
			case *types.Slice:
				return p.Value == nil || !mayHold(ty.Elem())
			case *types.Array:
				return p.Value == nil || !mayHold(ty.Elem())
			case *types.Basic:
				return true
			}
			return false
		case *ast.BinaryExpr:
			return !holds || isNil(t.info, p.X) || isNil(t.info, p.Y)
		case *ast.CallExpr:
			if !holds && p.Fun != e {
				return true
			}
			if t.info.Types[p.Fun].IsType() {
				return !mayHold(t.typeOf(p))
			}
			return p.Fun != e && r.onlyReadsCall(p, e)
		}
		return !holds
	}
}

// copyReads tells if each use of the local variable l, a copy, only reads the memory.
func (r *fieldReads) copyReads(l ast.Expr) bool {
	id, ok := ast.Unparen(l).(*ast.Ident)
	if !ok {
		return false
	}
	if id.Name == "_" {
		return true
	}
	v, _ := r.t.info.ObjectOf(id).(*types.Var)
	if v == nil || !in(r.body, posNode(v.Pos())) {
		return false // a variable of the package, a parameter or a result
	}
	if r.seen[v] {
		return true
	}
	r.seen[v] = true
	ok = true
	ast.Inspect(r.body, func(n ast.Node) bool {
		if u, is := n.(*ast.Ident); is && r.t.info.Uses[u] == v {
			if as, set := r.parent[u].(*ast.AssignStmt); !set || !slices.Contains(as.Lhs, ast.Expr(u)) {
				ok = ok && r.onlyReads(u)
			}
		}
		return ok
	})
	return ok
}

// onlyReadsCall tells if the call only reads the memory of its argument or receiver e.
func (r *fieldReads) onlyReadsCall(call *ast.CallExpr, e ast.Expr) bool {
	t := r.t
	switch {
	case isBuiltinCall(t.info, call, "len"), isBuiltinCall(t.info, call, "cap"):
		return true
	case isBuiltinCall(t.info, call, "copy"):
		return call.Args[0] != e && !mayHold(t.typeOf(e).Underlying().(*types.Slice).Elem())
	}
	fn := t.calledFunc(call)
	if fn == nil {
		return false
	}
	sig := fn.Type().(*types.Signature)
	args := call.Args
	if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok && sig.Recv() != nil {
		if types.IsInterface(sig.Recv().Type()) {
			return false
		}
		args = append([]ast.Expr{sel.X}, args...)
	}
	for v := range sig.Results().Variables() {
		if mayHold(v.Type()) && !isError(v.Type()) {
			return false
		}
	}
	for i, a := range args {
		if a == e && (sig.Variadic() && i >= len(allParams(sig))-1 || slices.Contains(t.inoutOf(fn), i)) {
			return false
		}
	}
	return true
}

// moved makes h.p the value of each parameter p that the statement s moves into h: for the
// contracts in the code after it, and for the caller (inoutValues).
func (f *funcCtx) moved(s *ast.AssignStmt) {
	if f.fd == nil {
		return // a function literal of a package-level variable
	}
	m := f.t.moveOf(f.fd.Body)
	if m == nil || m.def != s {
		return
	}
	f.didMove = true
	for _, p := range m.params {
		f.names[p.p] = atom(f.value(p.place))
	}
}

// movedPairs gives the pairs after the literal of m: a parameter that moved has no name
// any more.
func (m *structMove) movedPairs(s shareState) shareState {
	if s == nil {
		return nil
	}
	gone := func(v *types.Var) bool {
		return slices.ContainsFunc(m.params, func(p movedParam) bool { return p.p == v })
	}
	return s.filter(func(r sharePair) bool { return !gone(r.a.v) && !gone(r.b.v) })
}

// returnedPairs gives the pairs at a return after the literal: the parameter has the value
// of its field again.
func (m *structMove) returnedPairs(ids *shareIDs, s shareState) shareState {
	back := func(p sharePlace) []sharePlace {
		if p.v != m.h {
			return []sharePlace{p}
		}
		var out []sharePlace
		for _, q := range m.params {
			switch {
			case len(p.path) == 0:
				out = append(out, sharePlace{v: q.p})
			case p.path[0] == "."+q.field.Name():
				out = append(out, sharePlace{v: q.p, path: p.path[1:]})
			}
		}
		return out
	}
	return s.replace(ids, func(r sharePair) ([]sharePair, bool) {
		if r.a.v != m.h && r.b.v != m.h {
			return nil, true
		}
		out := []sharePair{r} // h stays until its block ends
		for _, a := range back(r.a) {
			for _, b := range back(r.b) {
				x := r
				x.a, x.b = a, b
				x.exact = r.exact && (r.a.v != m.h || len(r.a.path) > 0) && (r.b.v != m.h || len(r.b.path) > 0)
				if a.v != b.v || !samePath(a.path, b.path) {
					out = append(out, x)
				}
			}
		}
		return out, false
	})
}

// onlyRead tells if p is a field of the struct of m whose parameter the function only
// reads, so no write of the struct writes it.
func (m *structMove) onlyRead(p sharePlace, inout map[*types.Var]bool) bool {
	return m != nil && p.v == m.h && len(p.path) > 0 && slices.ContainsFunc(m.params, func(q movedParam) bool {
		return p.path[0] == "."+q.field.Name() && !inout[q.p]
	})
}
