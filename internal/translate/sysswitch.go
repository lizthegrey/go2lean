package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// switchStmt translates a switch with a value or with conditions. As in Go,
// the value is computed once, then the expressions of the cases one after the
// other until one is equal to it (or true), and default is taken only if none
// is, also if it is not the last clause.
func (sf *sysFunc) switchStmt(s *ast.SwitchStmt, index map[*ast.FuncDecl]int) {
	if s.Init != nil {
		sf.stmt(s.Init, index)
	}
	cond := func(e ast.Expr) string { return sf.expr(e) }
	if s.Tag != nil {
		cond = sf.switchTag(s)
	}
	end := sf.newLabel()
	dflt := end
	var bodies []int
	for _, c := range s.Body.List {
		cc := c.(*ast.CaseClause)
		body := sf.newLabel()
		bodies = append(bodies, body)
		if cc.List == nil {
			dflt = body
		}
		for _, e := range cc.List {
			next := sf.newLabel()
			sf.jz(e, cond(e), next)
			sf.jmp(e, body)
			sf.setLabel(next)
		}
	}
	sf.jmp(s, dflt)
	sf.loops = append(sf.loops, loopLabels{brk: end})
	for i, c := range s.Body.List {
		list := c.(*ast.CaseClause).Body
		sf.setLabel(bodies[i])
		if n := len(list); n > 0 {
			if b, ok := list[n-1].(*ast.BranchStmt); ok && b.Tok == token.FALLTHROUGH {
				sf.block(list[:n-1], index)
				sf.jmp(b, bodies[i+1])
				continue
			}
		}
		sf.block(list, index)
		sf.jmp(c, end)
	}
	sf.loops = sf.loops[:len(sf.loops)-1]
	sf.setLabel(end)
}

// switchTag computes the value of a switch, and gives the condition of a case.
// The condition is the translation of value == e, so the rules for a
// comparison are the ones of ==.
func (sf *sysFunc) switchTag(s *ast.SwitchStmt) func(ast.Expr) string {
	info := sf.t.info
	tv := info.Types[s.Tag]
	if name := sf.lockValue(tv.Type); name != "" {
		// Go compares the state of the two, and reads it. The model has a
		// number for each lock.
		sf.errorf(s.Tag, "a switch on "+name)
		return func(ast.Expr) string { return "(.lit 0)" }
	}
	if flatType(tv.Type) {
		sf.errorf(s.Tag, "a comparison of pointers to structs, or of structs with a lock in them")
		return func(ast.Expr) string { return "(.lit 0)" }
	}
	v := types.NewVar(s.Tag.Pos(), sf.t.pkg, "the value of the switch", tv.Type)
	if tv.Value == nil {
		tmp := sf.tmp()
		sf.assignTo(tmp, s.Tag, s)
		sf.locals[v] = tmp
	}
	return func(e ast.Expr) string {
		tag := &ast.Ident{NamePos: e.Pos(), Name: v.Name()}
		info.Uses[tag] = v
		info.Types[tag] = tv
		eq := &ast.BinaryExpr{X: tag, OpPos: e.Pos(), Op: token.EQL, Y: e}
		info.Types[eq] = types.TypeAndValue{Type: types.Typ[types.Bool]}
		return sf.expr(eq)
	}
}
