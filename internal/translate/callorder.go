package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Two or more calls in one assignment or return (issue #1566).
//
// Go makes the calls of a statement from left to right. It does not say when it reads a
// variable beside them. So splitConds rewrites
//
//	x, y := g.Add(a), g.Add(b)
//
// to x := g.Add(a); y := g.Add(b), and a return to a variable for each call, only if each
// value is a call or a simple expression, and so is each argument (ordered). A simple
// expression has the same value before, between and after the calls, and cannot panic.

// twoCalls tells if es has two calls or more, where one writes an argument or can wait
// (//lean:may_block). The model has an order for the other calls already.
func (s *condSplitter) twoCalls(es []ast.Expr) bool {
	n, writes := 0, false
	for _, e := range es {
		c, ok := ast.Unparen(e).(*ast.CallExpr)
		if !ok || !s.runs(c) {
			continue
		}
		n++
		writes = writes || s.calls(c)
		writes = writes || s.t.mayBlock(s.t.calledFunc(c))
	}
	return n > 1 && writes
}

// ordered tells if each value, and each pointer and index of a target in a node (ptrs, as in
// tuple), is a simple expression, or a value is a call of a function with simple arguments.
func (s *condSplitter) ordered(lhs, ptrs, rhs []ast.Expr) bool {
	for i, l := range lhs {
		if ptrs[i] != nil && !s.simple(ptrs[i]) {
			return false
		}
		for ptrs[i] != nil && l != ptrs[i] {
			switch x := l.(type) {
			case *ast.ParenExpr:
				l = x.X
			case *ast.SelectorExpr:
				l = x.X
			case *ast.StarExpr:
				l = x.X
			case *ast.IndexExpr:
				if !s.simple(x.Index) {
					return false
				}
				l = x.X
			default:
				return false
			}
		}
	}
	for _, e := range rhs {
		c, ok := ast.Unparen(e).(*ast.CallExpr)
		if !ok || !s.runs(c) {
			if !s.simple(e) {
				return false
			}
			continue
		}
		if s.t.calledFunc(c) == nil {
			return false // a function value, or a function literal
		}
		if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && s.t.info.Selections[sel] != nil {
			// p.Get() reads *p for a method of T, x.Get() reads x.T for one of an embedded T,
			// and a call of a method of a nil interface panics: Go does not say when.
			m := s.t.info.Selections[sel]
			if _, ptr := m.Obj().Type().(*types.Signature).Recv().Type().Underlying().(*types.Pointer); len(m.Index()) > 1 || types.IsInterface(m.Recv()) || !ptr && isPointerType(s.t.typeOf(sel.X)) {
				return false
			}
			// c.Next() for a struct c with a method of *T takes the address of c, which no
			// call changes. A pointer to a //lean:heap node is a value that Go reads, and
			// callArgs gives addr for it too.
			_, _, addr := s.t.callArgs(c)
			id, isID := ast.Unparen(sel.X).(*ast.Ident)
			if !s.simple(sel.X) && !(addr && !isPointerType(s.t.typeOf(sel.X)) && isID && s.local(id)) {
				return false
			}
		}
		for _, a := range c.Args {
			if !s.simple(a) {
				return false
			}
		}
	}
	return true
}

// simple tells if e has the same value before, between and after the calls of a statement,
// and cannot panic: a constant, nil, a function, a local variable that only the function itself
// can write, and operators on these that cannot panic.
func (s *condSplitter) simple(e ast.Expr) bool {
	info := s.t.info
	tv := info.Types[e]
	if tv.Value != nil || tv.IsNil() {
		return true
	}
	basic := func(e ast.Expr) bool {
		_, ok := s.t.typeOf(e).Underlying().(*types.Basic)
		return ok
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		v, ok := info.Uses[e].(*types.Var)
		return ok && s.local(e) && !(&funcCtx{t: s.t, fd: s.fd}).addressTaken(v, false)
	case *ast.UnaryExpr:
		if id, ok := ast.Unparen(e.X).(*ast.Ident); ok && e.Op == token.AND {
			return s.local(id) // the address, and not the value
		}
		return (e.Op == token.SUB || e.Op == token.NOT || e.Op == token.XOR) && s.simple(e.X)
	case *ast.BinaryExpr:
		switch e.Op {
		case token.QUO, token.REM, token.SHL, token.SHR:
			// A variable can be 0, or a negative count. Go refuses such a constant.
			if info.Types[e.Y].Value == nil {
				return false
			}
		}
		return basic(e.X) && basic(e.Y) && s.simple(e.X) && s.simple(e.Y)
	case *ast.CallExpr:
		if len(e.Args) != 1 || !s.t.noCall(e) || !s.simple(e.Args[0]) {
			return false
		}
		if info.Types[e.Fun].IsType() {
			return basic(e) && basic(e.Args[0])
		}
		_, isMap := s.t.typeOf(e.Args[0]).Underlying().(*types.Map)
		return !isMap // a call can change the length of a map
	}
	return false
}

// local tells if id is a local variable that no function literal uses.
func (s *condSplitter) local(id *ast.Ident) bool {
	info := s.t.info
	v, ok := info.Uses[id].(*types.Var)
	if !ok || v.IsField() || v.Parent() == s.t.pkg.Scope() {
		return false
	}
	used := false
	ast.Inspect(s.fd.Body, func(n ast.Node) bool {
		if l, ok := n.(*ast.FuncLit); ok {
			ast.Inspect(l, func(m ast.Node) bool {
				if x, ok := m.(*ast.Ident); ok && info.Uses[x] == types.Object(v) {
					used = true
				}
				return !used
			})
			return false
		}
		return !used
	})
	return !used
}

// first gives e, the value of the statement at i, a variable of its own.
func (s *condSplitter) first(e ast.Expr) (ast.Stmt, ast.Expr) {
	t := s.t
	v := types.NewVar(e.Pos(), t.pkg, "v", t.typeOf(e))
	def, use := &ast.Ident{NamePos: e.Pos(), Name: "v"}, &ast.Ident{NamePos: e.Pos(), Name: "v"}
	t.info.Defs[def], t.info.Uses[use] = v, v
	t.info.Types[use] = t.info.Types[e]
	return &ast.AssignStmt{Lhs: []ast.Expr{def}, TokPos: e.Pos(), Tok: token.DEFINE, Rhs: []ast.Expr{e}}, use
}

// returnCalls makes the calls of a return before it.
func (s *condSplitter) returnCalls(st *ast.ReturnStmt) []ast.Stmt {
	var out []ast.Stmt
	for i, e := range st.Results {
		if s.runs(e) {
			d, use := s.first(e)
			out = append(out, d)
			st.Results[i] = use
		}
	}
	return append(out, st)
}

// defineCalls makes a statement for each variable of x, y := f(a), g(b). A variable that is
// there already gets its value after all the calls, as their arguments can have it.
func (s *condSplitter) defineCalls(st *ast.AssignStmt) []ast.Stmt {
	var out, last []ast.Stmt
	set := func(l, r ast.Expr, tok token.Token) ast.Stmt {
		return &ast.AssignStmt{Lhs: []ast.Expr{l}, TokPos: st.TokPos, Tok: tok, Rhs: []ast.Expr{r}}
	}
	for i, l := range st.Lhs {
		id := l.(*ast.Ident)
		switch {
		case id.Name == "_":
			out = append(out, set(l, st.Rhs[i], token.ASSIGN))
		case s.t.info.Defs[id] != nil:
			out = append(out, set(l, st.Rhs[i], token.DEFINE))
		default:
			d, use := s.first(st.Rhs[i])
			s.t.info.Types[id] = types.TypeAndValue{Type: s.t.info.Uses[id].Type()} // := has none
			out, last = append(out, d), append(last, set(l, use, token.ASSIGN))
		}
	}
	return append(out, last...)
}
