package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

// A shift of the elements of a slice (#1566), where the elements hold memory:
//
//	copy(s[i:], s[i+1:])       copy(s[i+1:], s[i:])
//	s[len(s)-1] = x            s[i] = x
//
// After the copy one element is in the slice two times: on the left the last one is
// also the one before it, and on the right s[i] is also s[i+1]. The next statement
// writes over one of the two, so after it each element that is left is in the slice
// once: the elements moved, and none has a second name. For the copy alone the two
// names would live on, and that is an error.
//
// Nothing can see the slice between the two statements: they follow each other, and x
// and the place have no call, no read of the slice and no panic. If the copy does not
// panic, i+1 is at most len(s), so the write is in the slice.

// shifts gives the copies of body that are the first statement of a shift. The copy of
// an insert can be in an if with nothing else: without it the write is a plain one.
func (t *translator) shifts(body *ast.BlockStmt) map[*ast.CallExpr]bool {
	out := map[*ast.CallExpr]bool{}
	ast.Inspect(body, func(n ast.Node) bool {
		var list []ast.Stmt
		switch n := n.(type) {
		case *ast.BlockStmt:
			list = n.List
		case *ast.CaseClause:
			list = n.Body
		case *ast.CommClause:
			list = n.Body
		}
		for i := 0; i+1 < len(list); i++ {
			first, next := list[i], i+1
			inIf := false
			if st, ok := first.(*ast.IfStmt); ok && st.Init == nil && st.Else == nil && len(st.Body.List) == 1 && !hasCall(t.info, st.Cond) {
				first, inIf = st.Body.List[0], true
			}
			for next < len(list)-1 && isZeroVar(list[next]) {
				next++
			}
			if c := t.shift(first, list[next], inIf); c != nil {
				out[c] = true
			}
		}
		return true
	})
	return out
}

// shift gives the copy in first if first and over are a shift.
func (t *translator) shift(first, over ast.Stmt, inIf bool) *ast.CallExpr {
	es, ok := first.(*ast.ExprStmt)
	if !ok {
		return nil
	}
	c, ok := es.X.(*ast.CallExpr)
	if !ok || !isBuiltinCall(t.info, c, "copy") {
		return nil
	}
	dst, to, ok := t.shiftPart(c.Args[0])
	src, from, ok2 := t.shiftPart(c.Args[1])
	l, x := oneAssign(over, token.ASSIGN)
	if !ok || !ok2 || l == nil || !t.sameShiftPlace(dst, src) {
		return nil
	}
	root := memRoot(t.info, dst)
	at, ok := l.(*ast.IndexExpr)
	if !ok || !t.sameShiftPlace(at.X, dst) || !t.shiftValue(x, root) {
		return nil
	}
	switch {
	case from.v == to.v && from.k == to.k+1 && !inIf: // a delete
		if !t.lastIndex(at.Index, dst) {
			return nil
		}
	case from.v == to.v && to.k == from.k+1: // an insert
		if i, ok := t.shiftIndex(at.Index); !ok || i != from {
			return nil
		}
	default:
		return nil
	}
	return c
}

// shiftOffset is v+k, or k if v is nil.
type shiftOffset struct {
	v *types.Var
	k int64
}

// shiftPart gives the slice and the offset of a part s[i:].
func (t *translator) shiftPart(e ast.Expr) (ast.Expr, shiftOffset, bool) {
	se, ok := ast.Unparen(e).(*ast.SliceExpr)
	if !ok || se.High != nil || se.Slice3 {
		// The slice itself is s[0:].
		if _, isSlice := t.typeOf(e).Underlying().(*types.Slice); ok || !isSlice || !t.shiftPlace(e) {
			return nil, shiftOffset{}, false
		}
		return e, shiftOffset{}, true
	}
	if _, isSlice := t.typeOf(se.X).Underlying().(*types.Slice); !isSlice || !t.shiftPlace(se.X) {
		return nil, shiftOffset{}, false
	}
	if se.Low == nil {
		return se.X, shiftOffset{}, true
	}
	i, ok := t.shiftIndex(se.Low)
	return se.X, i, ok
}

// shiftPlace tells if e is a local variable or a parameter, or a field of one, also
// through pointers. The copy does not change which slice it is.
func (t *translator) shiftPlace(e ast.Expr) bool {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			v, ok := t.info.Uses[x].(*types.Var)
			return ok && !isGlobalVar(v)
		case *ast.StarExpr:
			e = x.X
		case *ast.SelectorExpr:
			if sel := t.info.Selections[x]; sel == nil || sel.Kind() != types.FieldVal {
				return false
			}
			e = x.X
		default:
			return false
		}
	}
}

// sameShiftPlace tells if a and b, which shiftPlace takes, are one place.
func (t *translator) sameShiftPlace(a, b ast.Expr) bool {
	switch x := ast.Unparen(a).(type) {
	case *ast.Ident:
		y, ok := ast.Unparen(b).(*ast.Ident)
		return ok && t.info.Uses[x] != nil && t.info.Uses[x] == t.info.Uses[y]
	case *ast.StarExpr:
		y, ok := ast.Unparen(b).(*ast.StarExpr)
		return ok && t.sameShiftPlace(x.X, y.X)
	case *ast.SelectorExpr:
		y, ok := ast.Unparen(b).(*ast.SelectorExpr)
		return ok && t.info.Uses[x.Sel] != nil && t.info.Uses[x.Sel] == t.info.Uses[y.Sel] && t.sameShiftPlace(x.X, y.X)
	}
	return false
}

// shiftIndex gives an index that is a constant, a variable of the function, or a
// variable with a constant added to it or taken from it.
func (t *translator) shiftIndex(e ast.Expr) (shiftOffset, bool) {
	e = ast.Unparen(e)
	if k, ok := t.smallConst(e); ok {
		return shiftOffset{k: k}, true
	}
	if id, ok := e.(*ast.Ident); ok {
		v, ok := t.info.Uses[id].(*types.Var)
		return shiftOffset{v: v}, ok && !isGlobalVar(v) && types.Identical(v.Type(), types.Typ[types.Int])
	}
	if b, ok := e.(*ast.BinaryExpr); ok && (b.Op == token.ADD || b.Op == token.SUB) {
		i, ok := t.shiftIndex(b.X)
		k, isConst := t.smallConst(b.Y)
		if ok && isConst && i.v != nil && i.k == 0 {
			if b.Op == token.SUB {
				k = -k
			}
			return shiftOffset{i.v, k}, true
		}
	}
	return shiftOffset{}, false
}

// smallConst gives the value of a constant less than a million, up or down.
func (t *translator) smallConst(e ast.Expr) (int64, bool) {
	c := t.info.Types[e].Value
	if c == nil || c.Kind() != constant.Int {
		return 0, false
	}
	k, ok := constant.Int64Val(c)
	return k, ok && -1_000_000 < k && k < 1_000_000
}

// lastIndex tells if e is len(s)-1.
func (t *translator) lastIndex(e, s ast.Expr) bool {
	b, ok := ast.Unparen(e).(*ast.BinaryExpr)
	if !ok || b.Op != token.SUB {
		return false
	}
	c, ok := ast.Unparen(b.X).(*ast.CallExpr)
	k, isConst := t.smallConst(b.Y)
	return ok && isConst && k == 1 && isBuiltinCall(t.info, c, "len") && t.sameShiftPlace(c.Args[0], s)
}

// shiftValue tells if the value x has no call, no panic and no read of the memory of
// root: a constant, a variable other than root, or a literal of these.
func (t *translator) shiftValue(x ast.Expr, root *types.Var) bool {
	x = ast.Unparen(x)
	if t.info.Types[x].Value != nil {
		return true
	}
	switch x := x.(type) {
	case *ast.Ident:
		if isNil(t.info, x) {
			return true
		}
		v, ok := t.info.Uses[x].(*types.Var)
		return ok && v != root && !isGlobalVar(v)
	case *ast.UnaryExpr:
		lit, ok := x.X.(*ast.CompositeLit)
		return ok && x.Op == token.AND && t.shiftValue(lit, root)
	case *ast.CompositeLit:
		if _, isMap := t.typeOf(x).Underlying().(*types.Map); isMap {
			return false
		}
		for _, e := range x.Elts {
			if kv, ok := e.(*ast.KeyValueExpr); ok {
				e = kv.Value
			}
			if !t.shiftValue(e, root) {
				return false
			}
		}
		return true
	}
	return false
}

// isZeroVar tells if s declares variables with no value: var zero T.
func isZeroVar(s ast.Stmt) bool {
	d, ok := s.(*ast.DeclStmt)
	if !ok {
		return false
	}
	gd, ok := d.Decl.(*ast.GenDecl)
	if !ok || gd.Tok != token.VAR {
		return false
	}
	for _, sp := range gd.Specs {
		if len(sp.(*ast.ValueSpec).Values) > 0 {
			return false
		}
	}
	return true
}

// shiftedPart tells if se is an argument of the copy of a shift.
func (f *funcCtx) shiftedPart(se *ast.SliceExpr) bool {
	c := f.callOfArg(se)
	if c == nil || f.fd == nil || f.fd.Body == nil {
		return false
	}
	if f.shiftCopies == nil {
		f.shiftCopies = f.t.shifts(f.fd.Body)
	}
	return f.shiftCopies[c]
}

// isShift tells if c is the copy of a shift.
func (fl *pairFlow) isShift(c *ast.CallExpr) bool {
	if !isBuiltinCall(fl.t.info, c, "copy") {
		return false
	}
	if fl.shiftCopies == nil {
		fl.shiftCopies = fl.t.shifts(fl.body)
	}
	return fl.shiftCopies[c]
}

// shifted gives the place a, which is in an element of the slice p, after the copy c of
// a shift: it is in some element. The slice itself has the memory that it had.
func (fl *pairFlow) shifted(c *ast.CallExpr, a, p sharePlace) (sharePlace, bool) {
	n := len(p.path)
	if len(a.path) <= n || !fl.isShift(c) {
		return a, false
	}
	return p.at("s[]").at(a.path[n+1:]...), true
}

// shiftPairs adds the pairs in the slice after the copy c of a shift. If two elements
// share memory already, any two can share it now.
func (fl *pairFlow) shiftPairs(s shareState, c *ast.CallExpr) {
	p, ok := fl.writePlace(c.Args[0])
	if !ok {
		return
	}
	for _, r := range s.sortedOf(p.v) {
		if r.a.v == p.v && r.b.v == p.v && comparablePaths(r.a.path, p.path) && comparablePaths(r.b.path, p.path) {
			at := p.at("s[]")
			s.add(fl.ids, sharePair{a: at, b: at, aLong: true, bLong: true})
			return
		}
	}
}
