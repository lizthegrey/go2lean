package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// checkNodeRanges rejects a write in the body of a range loop over a slice or a map of a node,
// if the loop can read what it writes (issue #1754):
//
//	for _, x := range p.s {
//		q.s[1] = 9 // q can be p
//		set(p)
//	}
//
// Go reads each element from the node at its pass, and the model from a copy before the loop.
// checkRanges knows only a write that names p, so here each write of the field s of a node of
// the type counts, whatever pointer it goes through, and each call that can do one (heapEff).
//
// Two writes are permitted. p.s = v gives the node another slice or map: the loop goes on with
// the old one, in Go too, and v is new memory or p.s with more elements. It is not permitted if
// v is a part of p.s: an append to a shorter slice writes the elements of the old one.
// p.s[i] = v, with i the index of the pass, writes an element that Go has read.
//
// A deferred call runs after the loop, so only its operands count.
//
// checkStateUses has the rule for a package-level variable.
func (t *translator) checkNodeRanges(body ast.Node) {
	ast.Inspect(body, func(n ast.Node) bool {
		r, ok := n.(*ast.RangeStmt)
		if !ok {
			return true
		}
		ty := t.typeOf(r.X)
		if ty == nil {
			return true
		}
		switch ty.Underlying().(type) {
		case *types.Map:
		case *types.Slice, *types.Pointer: // a pointer to an array
			if r.Value == nil || isBlank(r.Value) {
				return true // only the length, one time
			}
		default:
			return true // an array: Go copies it too
		}
		tn, field := t.heapWriteTarget(r.X)
		if tn == nil {
			return true
		}
		t.nodeRangeWrites(r, tn, field)
		return true
	})
}

// nodeRangeWrites reports the writes of the field of a node in the body of r.
func (t *translator) nodeRangeWrites(r *ast.RangeStmt, tn *types.TypeName, field string) {
	hits := func(e *heapEffect) bool {
		return e != nil && (e.writes[tn][field] || e.writes[tn]["*"] || field == "*" && len(e.writes[tn]) > 0)
	}
	if !hits(t.heapEffectOf(r.Body)) {
		return
	}
	// whole tells if the target l is the field, or the whole node, and not a place in it.
	whole := func(l ast.Expr) bool {
		switch x := ast.Unparen(l).(type) {
		case *ast.SelectorExpr:
			return t.isHeapPtrExpr(x.X)
		case *ast.StarExpr:
			return t.isHeapPtrExpr(x.X)
		}
		return false
	}
	targets := func(l ast.Expr) bool {
		to, f := t.heapWriteTarget(l)
		return to == tn && (f == field || f == "*" || field == "*")
	}
	moved := false
	eachTarget(r.Body, func(l ast.Expr) { moved = moved || targets(l) && whole(l) })
	report := func(at ast.Node, how string) {
		t.unsupportedFix(at, "a write in the body of a range loop to the slice or the map of a //lean:heap node that the loop reads",
			"a write in the body of a range loop over "+types.ExprString(r.X)+", "+how+", that can change what the loop reads: in Go the loop reads the elements from the node at each pass, and the model reads them from a copy before the loop (issue #1754)",
			"Write after the loop, or use a loop over the indexes that reads the element itself (for i := range p.s { x := p.s[i] … }).")
	}
	eachTarget(r.Body, func(l ast.Expr) {
		if targets(l) && !whole(l) && (moved || !t.rangeElem(r, l)) {
			report(l, "to "+types.ExprString(l))
		}
	})
	var visit func(n ast.Node) bool
	visit = func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false // as in heapEffectOf
		case *ast.DeferStmt:
			if sel, ok := ast.Unparen(n.Call.Fun).(*ast.SelectorExpr); ok {
				ast.Inspect(sel.X, visit)
			}
			for _, a := range n.Call.Args {
				ast.Inspect(a, visit)
			}
			return false
		case *ast.AssignStmt:
			if !slices.ContainsFunc(n.Lhs, func(l ast.Expr) bool { return targets(l) && whole(l) }) {
				break
			}
			for _, v := range n.Rhs {
				if _, ok := ast.Unparen(v).(*ast.SliceExpr); ok {
					report(n, "that gives a node a part of its slice, so that an append writes the old one")
				}
			}
		case *ast.CallExpr:
			if t.callWrites(n, hits) {
				report(n, "in the call of "+types.ExprString(n.Fun))
				return false
			}
		}
		return true
	}
	ast.Inspect(r.Body, visit)
}

// callWrites tells if the call c itself has an effect that hits, without the calls in its
// arguments.
func (t *translator) callWrites(c *ast.CallExpr, hits func(*heapEffect) bool) bool {
	if hits(t.callEffect(c)) {
		return true
	}
	e := newHeapEffect()
	target := func(l ast.Expr) {
		if u, ok := ast.Unparen(l).(*ast.UnaryExpr); ok && u.Op == token.AND {
			l = u.X
		}
		if tn, f := t.heapWriteTarget(l); tn != nil {
			e.write(tn, f)
		}
	}
	for _, a := range t.inoutArgs(c) {
		target(a)
	}
	if (isBuiltinCall(t.info, c, "delete") || isBuiltinCall(t.info, c, "clear")) && len(c.Args) > 0 {
		target(c.Args[0])
	}
	return hits(e)
}

// eachTarget calls visit for each target of an assignment, x++ and a range in n.
func eachTarget(n ast.Node, visit func(l ast.Expr)) {
	ast.Inspect(n, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				visit(l)
			}
		case *ast.IncDecStmt:
			visit(n.X)
		case *ast.RangeStmt:
			if n.Tok == token.ASSIGN {
				for _, l := range []ast.Expr{n.Key, n.Value} {
					if l != nil {
						visit(l)
					}
				}
			}
		}
		return true
	})
}
