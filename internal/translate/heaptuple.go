package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// An assignment of two or more values with a target in a //lean:heap node (issue #1566).
//
// Go first evaluates the pointers and the indexes of the targets, and the values. Then it
// writes the targets from left to right. A write that panics, as through a nil pointer, leaves
// the writes before it. So splitConds rewrites
//
//	e.prev.next, e.next.prev = e.next, e.prev
//
// before the analyses of shared memory, to
//
//	p, p_1 := e.prev, e.next
//	v, v_1 := e.next, e.prev
//	p.next = v
//	p_1.prev = v_1
//
// with a statement for each. A name that no target writes, a constant, and a new value that reads
// nothing (fixed) need no variable. A slice or a map in a variable is not new for a node.
//
// It is not done, and the assignment stays an error (checkHeapAssign), if
//
//   - the statement has a call, other than len, cap, min, max, new, make and a conversion,
//     and is not one of callorder.go;
//   - a target is not a variable, _ or a place in a node;
//   - a target is an element of a slice or a map of a node, and another one can write a slice
//     or a map: Go reads the slice before the writes, and p.xs[i] = v reads it after them.
func (s *condSplitter) tuple(st *ast.AssignStmt) []ast.Stmt {
	t := s.t
	if st.Tok != token.ASSIGN || len(st.Lhs) < 2 || len(st.Lhs) != len(st.Rhs) {
		return nil
	}
	f := &funcCtx{t: t}
	written := map[types.Object]bool{} // the variables that are targets
	ptrs := make([]ast.Expr, len(st.Lhs))
	heap, element, holds := false, false, 0
	for i, l := range st.Lhs {
		if id, ok := ast.Unparen(l).(*ast.Ident); ok {
			if o := t.info.ObjectOf(id); o != nil {
				written[o] = true
			}
		} else {
			ptr, rest := f.heapTarget(l)
			if ptr == nil {
				return nil
			}
			ptrs[i], heap = ptr, true
			for _, e := range rest {
				if x, ok := e.(*ast.IndexExpr); ok {
					if _, ok := t.typeOf(x.X).Underlying().(*types.Array); !ok {
						element = true
					}
				}
			}
		}
		if ty := t.typeOf(l); ty != nil && mayHold(ty) {
			holds++
		}
	}
	if element && holds > 0 {
		return nil
	}
	if slices.ContainsFunc(append(append([]ast.Expr(nil), st.Lhs...), st.Rhs...), s.runs) {
		if !s.ordered(st.Lhs, ptrs, st.Rhs) || !heap && !s.twoCalls(st.Rhs) {
			return nil
		}
	} else if !heap {
		return nil
	}

	var out []ast.Stmt
	// keep gives e, or a new variable that has its value before the writes.
	keep := func(e ast.Expr, name string) ast.Expr {
		if tv := t.info.Types[e]; tv.Value != nil || tv.IsNil() {
			return e
		}
		if id, ok := ast.Unparen(e).(*ast.Ident); ok && !written[t.info.Uses[id]] {
			return e
		}
		if s.fixed(e, written) {
			return e
		}
		v := types.NewVar(e.Pos(), t.pkg, name, t.typeOf(e))
		def, use := &ast.Ident{NamePos: e.Pos(), Name: name}, &ast.Ident{NamePos: e.Pos(), Name: name}
		t.info.Defs[def], t.info.Uses[use] = v, v
		t.info.Types[use] = t.info.Types[e]
		if t.kept == nil {
			t.kept = map[types.Object]ast.Expr{}
		}
		t.kept[v] = e
		out = append(out, &ast.AssignStmt{Lhs: []ast.Expr{def}, TokPos: e.Pos(), Tok: token.DEFINE, Rhs: []ast.Expr{e}})
		return use
	}
	for i, l := range st.Lhs {
		if ptrs[i] != nil {
			s.operands(l, ptrs[i], keep)
		}
	}
	vals := make([]ast.Expr, len(st.Rhs))
	for i, r := range st.Rhs {
		vals[i] = keep(r, "v")
	}
	for i, l := range st.Lhs {
		out = append(out, &ast.AssignStmt{Lhs: []ast.Expr{l}, TokPos: st.TokPos, Tok: token.ASSIGN, Rhs: []ast.Expr{vals[i]}})
	}
	return out
}

// operands puts what keep gives in the place of the pointer ptr and of each index of the target l.
func (s *condSplitter) operands(l, ptr ast.Expr, keep func(ast.Expr, string) ast.Expr) {
	in := func(x *ast.Expr) {
		if *x == ptr {
			*x = keep(ptr, "p")
		} else {
			s.operands(*x, ptr, keep)
		}
	}
	switch l := l.(type) {
	case *ast.ParenExpr:
		in(&l.X)
	case *ast.SelectorExpr:
		in(&l.X)
	case *ast.StarExpr:
		in(&l.X)
	case *ast.IndexExpr:
		in(&l.X)
		l.Index = keep(l.Index, "i")
	}
}

// runs tells if e has a call that runs code of a function, or a function literal.
func (s *condSplitter) runs(e ast.Expr) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			found = true
		case *ast.CallExpr:
			found = found || !s.t.noCall(n) && !slices.ContainsFunc([]string{"new", "make", "min", "max"}, func(b string) bool { return isBuiltinCall(s.t.info, n, b) })
		}
		return !found
	})
	return found
}

// fixed tells if e is a composite literal, its address, or a call of new or make, that reads no
// memory and no variable in written, and cannot panic: it gives the same value after the writes.
func (s *condSplitter) fixed(e ast.Expr, written map[types.Object]bool) bool {
	info := s.t.info
	if tv := info.Types[e]; tv.Value != nil || tv.IsNil() {
		return true
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return !written[info.Uses[e]]
	case *ast.UnaryExpr:
		return e.Op == token.AND && s.fixed(e.X, written)
	case *ast.CompositeLit:
		for _, x := range e.Elts {
			if kv, ok := x.(*ast.KeyValueExpr); ok {
				if !s.fixed(kv.Key, written) { // a field of a struct is not in written
					return false
				}
				x = kv.Value
			}
			if !s.fixed(x, written) {
				return false
			}
		}
		return true
	case *ast.CallExpr:
		if !isBuiltinCall(info, e, "new") && !isBuiltinCall(info, e, "make") {
			return false
		}
		for _, a := range e.Args[1:] {
			if info.Types[a].Value == nil {
				return false // a length that is negative panics
			}
		}
		return true
	}
	return false
}
