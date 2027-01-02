package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// A function literal of sort.Search that reads the heap (issue #90).
//
// A function literal is a function of Lean in GoM: it has no heap. But in
//
//	i := sort.Search(len(p.edges), func(i int) bool { return p.edges[i].label >= c })
//
// the literal runs only while sort.Search runs, and nothing writes the heap then:
// sort.Search writes nothing, and the literal is one of plain reads
// (onlyReadsPlaces). So each of its reads sees the heap as it is at the call. The model
// takes that heap in a variable before the statement, and the literal reads it
// (Heap.loadAt).
//
// The statement has to be an assignment of only this call to a variable, and the
// other argument must not call a function that uses the heap. Else the heap before the
// statement could be another one than the heap at the call.

// searchLit gives the function literal of the statement s if it is
// x := sort.Search(n, func(i int) bool { … }), or x = ….
func (t *translator) searchLit(s ast.Node) *ast.FuncLit {
	as, ok := s.(*ast.AssignStmt)
	if !ok || as == nil || as.Tok != token.DEFINE && as.Tok != token.ASSIGN || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		return nil
	}
	if _, ok := ast.Unparen(as.Lhs[0]).(*ast.Ident); !ok {
		return nil
	}
	c, ok := ast.Unparen(as.Rhs[0]).(*ast.CallExpr)
	if !ok || len(c.Args) != 2 || !isPkgFunc(t.info, c, "sort", "Search") {
		return nil
	}
	lit, _ := ast.Unparen(c.Args[1]).(*ast.FuncLit)
	return lit
}

// heapSearchLit is searchLit for a literal that reads the heap, in a statement for
// which the model has the heap at the call. It gives nil for the other ones.
func (t *translator) heapSearchLit(s ast.Node) *ast.FuncLit {
	lit := t.searchLit(s)
	if lit == nil || len(lit.Body.List) != 1 {
		return nil
	}
	ret, ok := lit.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 || !t.onlyReadsPlaces(ret.Results[0]) {
		return nil
	}
	n := ast.Unparen(s.(*ast.AssignStmt).Rhs[0]).(*ast.CallExpr).Args[0]
	if !t.onlyReadsPlaces(n) {
		return nil
	}
	reads := false
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		reads = reads || n != nil && t.heapDirect(n)
		return !reads
	})
	if !reads {
		return nil
	}
	return lit
}

// onlyReadsPlaces tells if e only reads variables, fields and elements, and computes
// with them: no call but len and a conversion, no address, no literal and no receive.
func (t *translator) onlyReadsPlaces(e ast.Expr) bool {
	ok := true
	ast.Inspect(e, func(n ast.Node) bool {
		switch n := n.(type) {
		case nil, *ast.Ident, *ast.BasicLit, *ast.ParenExpr, *ast.BinaryExpr, *ast.IndexExpr, *ast.StarExpr:
		case *ast.SelectorExpr:
			if sel := t.info.Selections[n]; sel != nil && sel.Kind() != types.FieldVal {
				ok = false
			}
		case *ast.UnaryExpr:
			ok = ok && n.Op != token.AND && n.Op != token.ARROW
		case *ast.CallExpr:
			if tv := t.info.Types[n.Fun]; tv.IsType() {
				return ok
			}
			ok = ok && isBuiltinCall(t.info, n, "len")
		default:
			ok = false
		}
		return ok
	})
	return ok
}

// heapSearchLits gives the literals of heapSearchLit in the body of a function. A
// statement in another function literal is not one: it has no heap to read.
func (t *translator) heapSearchLits(body ast.Node) map[*ast.FuncLit]bool {
	var out map[*ast.FuncLit]bool
	ast.Inspect(body, func(n ast.Node) bool {
		if _, ok := n.(*ast.FuncLit); ok {
			return false
		}
		if lit := t.heapSearchLit(n); lit != nil {
			if out == nil {
				out = map[*ast.FuncLit]bool{}
			}
			out[lit] = true
		}
		return true
	})
	return out
}

// writesDuring gives the writes that can come while lit still runs. If lit is the
// literal of the sort.Search of the statement s, that is only a write of s itself:
// sort.Search does not keep the literal, and a loop makes a new one each time.
func (t *translator) writesDuring(lit *ast.FuncLit, s ast.Node, writes []writeSite) []writeSite {
	if t.searchLit(s) != lit {
		return writes
	}
	return slices.DeleteFunc(writes, func(w writeSite) bool { return w.stmt != nil && w.stmt != s })
}
