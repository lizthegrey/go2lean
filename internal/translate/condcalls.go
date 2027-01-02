package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Calls that write an argument, in a condition.
//
// for t.Next() { … } calls Next before each pass, and a && t.Next() only if a is true.
// hoistInout makes such a call before its statement, so it can do neither. splitConds rewrites
// the code to statements that can, as Go defines them:
//
//	for c { X }              for { if !c { break }; X }
//	if !(a && b) { break }   if !a { break }; if !b { break }
//	if !(a || b) { break }   if !a { if !b { break } }
//	if a && b { X }          if a { if b { X } }
//	return a || b            cond := a; if !cond { cond = b }; return cond
//
// A continue of the loop goes to the post statement and then to the condition, in both forms.
// It is done after findInOut, which finds the calls, and before the analyses of shared memory,
// so these see the statements in the order in which Go runs them. The new nodes have the places
// of the condition in the text.
type condSplitter struct {
	t  *translator
	fd *ast.FuncDecl // the function that it rewrites
}

func (t *translator) splitConds(funcs []*ast.FuncDecl) {
	s := &condSplitter{t: t}
	for _, fd := range funcs {
		if fd.Body != nil {
			s.fd = fd
			s.block(fd.Body)
		}
	}
}

// calls tells if e has a call that writes an argument.
func (s *condSplitter) calls(e ast.Node) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok && !s.t.noCall(c) && s.t.plainInout(c) {
			found = true
		}
		return !found
	})
	return found
}

// lazy tells if e has such a call in the right side of its && or ||, or in the left side with
// a use of the memory that the call can write in the right side.
func (s *condSplitter) lazy(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		return x.Op == token.NOT && s.lazy(x.X)
	case *ast.BinaryExpr:
		return (x.Op == token.LAND || x.Op == token.LOR) && (s.calls(x.Y) || s.lazy(x.X) || s.calls(x.X) && s.uses(x.Y, x.X))
	}
	return false
}

// uses tells if e uses a variable that a call in x can write: one that can hold memory, a
// package-level variable, or one of x.
func (s *condSplitter) uses(e, x ast.Expr) bool {
	vars := func(e ast.Expr, is func(v *types.Var) bool) (found bool) {
		ast.Inspect(e, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				if v, ok := s.t.info.Uses[id].(*types.Var); ok && !v.IsField() {
					found = found || is(v)
				}
			}
			return !found
		})
		return found
	}
	return vars(e, func(v *types.Var) bool {
		return mayHold(v.Type()) || v.Parent() == s.t.pkg.Scope() || vars(x, func(w *types.Var) bool { return v == w })
	})
}

func (s *condSplitter) block(b *ast.BlockStmt) {
	if b != nil {
		b.List = s.list(b.List)
	}
}

func (s *condSplitter) list(list []ast.Stmt) []ast.Stmt {
	var out []ast.Stmt
	for _, st := range list {
		out = append(out, s.stmt(st)...)
	}
	return out
}

func (s *condSplitter) stmt(st ast.Stmt) []ast.Stmt {
	// The statement before the condition of an if or the tag of a switch: if it becomes more
	// than one, they go before the if, in a block for their variables.
	var init *ast.Stmt
	switch st := st.(type) {
	case *ast.IfStmt:
		init = &st.Init
	case *ast.SwitchStmt:
		init = &st.Init
	case *ast.TypeSwitchStmt:
		init = &st.Init
	}
	if init != nil && *init != nil {
		if l := s.stmt(*init); len(l) > 1 {
			*init = nil
			return []ast.Stmt{&ast.BlockStmt{Lbrace: st.Pos(), List: append(l, s.stmt(st)...), Rbrace: st.End()}}
		}
	}
	switch st := st.(type) {
	case *ast.BlockStmt:
		s.block(st)
	case *ast.LabeledStmt:
		st.Stmt = one(s.stmt(st.Stmt), st.Stmt)
	case *ast.SwitchStmt:
		s.clauses(st.Body)
	case *ast.TypeSwitchStmt:
		s.clauses(st.Body)
	case *ast.RangeStmt:
		s.block(st.Body)
	case *ast.ForStmt:
		s.block(st.Body)
		if st.Cond != nil && s.calls(st.Cond) {
			test := s.list(s.leave(st.Cond, false))
			st.Cond = nil
			st.Body.List = append(test, st.Body.List...)
		}
	case *ast.IfStmt:
		s.block(st.Body)
		if st.Else != nil {
			st.Else = one(s.stmt(st.Else), st.Else)
		}
		if !s.lazy(st.Cond) {
			break
		}
		var out []ast.Stmt
		if b, ok := ast.Unparen(st.Cond).(*ast.BinaryExpr); ok && b.Op == token.LAND && st.Else == nil {
			st.Cond = b.X
			st.Body = &ast.BlockStmt{Lbrace: st.Body.Lbrace, List: s.stmt(&ast.IfStmt{If: b.Y.Pos(), Cond: b.Y, Body: st.Body}), Rbrace: st.Body.Rbrace}
			return s.stmt(st)
		}
		if st.Init != nil {
			out = append(out, st.Init)
			st.Init = nil
		}
		out = append(out, s.value(&st.Cond)...)
		if len(out) > 1 {
			return []ast.Stmt{&ast.BlockStmt{Lbrace: st.If, List: append(out, st), Rbrace: st.End()}}
		}
	case *ast.ReturnStmt:
		if len(st.Results) == 1 && s.lazy(st.Results[0]) {
			return append(s.value(&st.Results[0]), st)
		}
		if s.twoCalls(st.Results) && s.ordered(nil, nil, st.Results) {
			return s.returnCalls(st)
		}
	case *ast.AssignStmt:
		if l := s.tuple(st); l != nil {
			return l
		}
		if st.Tok == token.DEFINE && len(st.Lhs) == len(st.Rhs) && s.twoCalls(st.Rhs) && s.ordered(nil, nil, st.Rhs) {
			return s.defineCalls(st)
		}
		if len(st.Lhs) == 1 && len(st.Rhs) == 1 && s.lazy(st.Rhs[0]) {
			if _, ok := ast.Unparen(st.Lhs[0]).(*ast.Ident); ok {
				return append(s.value(&st.Rhs[0]), st)
			}
		}
	}
	return []ast.Stmt{st}
}

// one gives the statements list, made of st, as one statement.
func one(list []ast.Stmt, st ast.Stmt) ast.Stmt {
	if len(list) == 1 {
		return list[0]
	}
	return &ast.BlockStmt{Lbrace: st.Pos(), List: list, Rbrace: st.End()}
}

func (s *condSplitter) clauses(b *ast.BlockStmt) {
	for _, c := range b.List {
		if cc, ok := c.(*ast.CaseClause); ok {
			cc.Body = s.list(cc.Body)
		}
	}
}

// leave gives the statements that leave the loop if c is when.
func (s *condSplitter) leave(c ast.Expr, when bool) []ast.Stmt {
	if s.lazy(c) {
		switch x := ast.Unparen(c).(type) {
		case *ast.UnaryExpr:
			return s.leave(x.X, !when)
		case *ast.BinaryExpr:
			if (x.Op == token.LAND) != when {
				return append(s.leave(x.X, when), s.leave(x.Y, when)...)
			}
			// Both sides have to be when: the right one is made only if the left one is.
			return []ast.Stmt{s.ifStmt(s.is(x.X, when), s.leave(x.Y, when))}
		}
	}
	return []ast.Stmt{s.ifStmt(s.is(c, when), []ast.Stmt{&ast.BranchStmt{TokPos: c.Pos(), Tok: token.BREAK}})}
}

func (s *condSplitter) ifStmt(c ast.Expr, body []ast.Stmt) ast.Stmt {
	return &ast.IfStmt{If: c.Pos(), Cond: c, Body: &ast.BlockStmt{Lbrace: c.End(), List: body, Rbrace: c.End()}}
}

// is gives c or !c.
func (s *condSplitter) is(c ast.Expr, when bool) ast.Expr {
	if when {
		return c
	}
	if u, ok := ast.Unparen(c).(*ast.UnaryExpr); ok && u.Op == token.NOT {
		return u.X
	}
	x := ast.Expr(&ast.ParenExpr{Lparen: c.Pos(), X: c, Rparen: c.End()})
	if _, ok := ast.Unparen(c).(*ast.BinaryExpr); !ok {
		x = c
	}
	n := &ast.UnaryExpr{OpPos: c.Pos(), Op: token.NOT, X: x}
	s.t.info.Types[x] = s.t.info.Types[c]
	s.t.info.Types[n] = s.t.info.Types[c]
	return n
}

// value gives the statements that give the value of *e, a lazy condition, to a new variable,
// and puts the variable in its place.
func (s *condSplitter) value(e *ast.Expr) []ast.Stmt {
	t := s.t
	c := *e
	v := types.NewVar(c.Pos(), t.pkg, "cond", types.Typ[types.Bool])
	use := func() *ast.Ident {
		id := &ast.Ident{NamePos: c.Pos(), Name: "cond"}
		t.info.Uses[id] = v
		t.info.Types[id] = types.TypeAndValue{Type: v.Type()}
		return id
	}
	// set gives x to the variable, or !x if when is false: !(a && b) is !a || !b.
	var set func(x ast.Expr, when bool) []ast.Stmt
	first := true
	set = func(x ast.Expr, when bool) []ast.Stmt {
		if s.lazy(x) {
			switch b := ast.Unparen(x).(type) {
			case *ast.UnaryExpr:
				return set(b.X, !when)
			case *ast.BinaryExpr:
				out := set(b.X, when)
				return append(out, s.ifStmt(s.is(use(), (b.Op == token.LAND) == when), set(b.Y, when)))
			}
		}
		a := &ast.AssignStmt{Lhs: []ast.Expr{use()}, TokPos: x.Pos(), Tok: token.ASSIGN, Rhs: []ast.Expr{s.is(x, when)}}
		if first {
			first = false
			id := &ast.Ident{NamePos: c.Pos(), Name: "cond"}
			t.info.Defs[id] = v
			a.Lhs[0], a.Tok = id, token.DEFINE
		}
		return []ast.Stmt{a}
	}
	out := set(c, true)
	*e = use()
	return out
}
