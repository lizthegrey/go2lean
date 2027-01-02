package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

// scanMeasure gives the measure of a loop that scans: each path of the body to the next pass
// has a step, and each other path leaves the loop.
//
//	for i < len(b) {          // len(b) - i
//		if isDigit(b[i]) {
//			i++
//			continue
//		}
//		break
//	}
//	for len(b) > 0 && b[0] == ' ' {          // len(b)
//		b = b[1:]
//	}
//
// As for the other measures, Lean proves it.
func (t *translator) scanMeasure(fs *ast.ForStmt) string {
	// i < e, where each step goes toward e.
	for _, c := range conjuncts(fs.Cond) {
		cond, ok := ast.Unparen(c).(*ast.BinaryExpr)
		if !ok {
			continue
		}
		i, ok := ast.Unparen(cond.X).(*ast.Ident)
		if !ok {
			continue
		}
		op := token.ADD
		switch cond.Op {
		case token.LSS, token.LEQ:
		case token.GTR, token.GEQ:
			op = token.SUB
		default:
			continue
		}
		v := t.info.Uses[i]
		reads := map[types.Object]bool{v: true}
		if v == nil || !isInteger(t.info.TypeOf(i)) || !t.simpleBound(cond.Y, reads) {
			continue
		}
		toward := func(s ast.Stmt) bool {
			steps := t.stepsOf(s)
			for o := range steps {
				if o != v && reads[o] {
					return false
				}
			}
			return steps[v].k != nil && steps[v].op == op
		}
		if (&pathCheck{t, toward, reads}).loop(fs) {
			return t.countMeasure(fs.Cond, c, map[types.Object]varStep{v: {op, constant.MakeInt64(1)}}, nil)
		}
	}
	// b = b[k:] or b = b[:len(b)-k]: the slice or the string gets shorter. A condition that can change
	// b is in the body here: splitConds has moved it.
	var cuts []*ast.Ident
	ast.Inspect(fs.Body, func(n ast.Node) bool {
		if s, ok := n.(ast.Stmt); ok {
			if id := t.cutOf(s); id != nil {
				cuts = append(cuts, id)
			}
		}
		return true
	})
	for _, id := range cuts {
		v := t.info.Uses[id]
		reads := map[types.Object]bool{v: true}
		cut := func(s ast.Stmt) bool {
			x := t.cutOf(s)
			return x != nil && t.info.Uses[x] == v
		}
		// The variable must be one of the code around the loop.
		if v.Pos() < fs.Body.Pos() && (&pathCheck{t, cut, reads}).loop(fs) {
			return "len(" + id.Name + ")"
		}
	}
	return ""
}

// cutOf gives the local variable b if s is b = b[k:], b = b[x+k:] or b = b[:len(b)-k] with a
// constant k of 1 or more, for a slice or a string.
func (t *translator) cutOf(s ast.Stmt) *ast.Ident {
	as, ok := s.(*ast.AssignStmt)
	if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		return nil
	}
	id, ok := ast.Unparen(as.Lhs[0]).(*ast.Ident)
	e, ok2 := ast.Unparen(as.Rhs[0]).(*ast.SliceExpr)
	if !ok || !ok2 {
		return nil
	}
	v, ok := t.info.Uses[id].(*types.Var)
	if !ok || v.Parent() == t.pkg.Scope() {
		return nil
	}
	if _, isSlice := underlying(v.Type()).(*types.Slice); !isSlice && !isString(underlying(v.Type())) {
		return nil
	}
	isV := func(e ast.Expr) bool {
		x, ok := ast.Unparen(e).(*ast.Ident)
		return ok && t.info.Uses[x] == v
	}
	positive := func(e ast.Expr) bool {
		k := t.info.Types[e].Value
		return k != nil && constant.Sign(constant.ToInt(k)) > 0
	}
	if !isV(e.X) {
		return nil
	}
	switch {
	case e.Low != nil && e.High == nil:
		if positive(e.Low) {
			return id
		}
		if b, ok := ast.Unparen(e.Low).(*ast.BinaryExpr); ok && b.Op == token.ADD && positive(b.Y) {
			return id
		}
	case e.Low == nil && e.High != nil:
		b, ok := ast.Unparen(e.High).(*ast.BinaryExpr)
		if !ok || b.Op != token.SUB || !positive(b.Y) {
			return nil
		}
		if c, ok := ast.Unparen(b.X).(*ast.CallExpr); ok && len(c.Args) == 1 && isV(c.Args[0]) {
			if f, ok := ast.Unparen(c.Fun).(*ast.Ident); ok && f.Name == "len" && t.info.Types[f].IsBuiltin() {
				return id
			}
		}
	}
	return nil
}

// A pathCheck looks at the paths of the body of a loop. step tells if a statement is a step,
// and no other statement may change vars.
type pathCheck struct {
	t    *translator
	step func(ast.Stmt) bool
	vars map[types.Object]bool
}

// loop tells if each pass of fs that gets to the next one has a step.
func (p *pathCheck) loop(fs *ast.ForStmt) bool {
	stepped := false
	if fs.Post != nil {
		stepped = p.step(fs.Post)
		if !stepped && p.t.changesIn(fs.Post, p.vars) {
			return false
		}
	}
	end, _, ok := p.list(fs.Body.List, stepped, false)
	return ok && end.stepped()
}

// A reach is a set of paths that get to one place: if there are some, and if there are some
// with no step.
type reach struct{ some, without bool }

func (r reach) stepped() bool { return !r.without }

func (r reach) or(o reach) reach { return reach{r.some || o.some, r.without || o.without} }

// list looks at the paths through stmts, where before tells if there was a step before them. end
// are the paths that get to their end, and breaks those that get to a break of the switch around
// them. ok is false if a path gets to the next pass with no step, or if p does not know.
func (p *pathCheck) list(stmts []ast.Stmt, before, inSwitch bool) (end, breaks reach, ok bool) {
	stepped := before
	for _, s := range stmts {
		next := reach{} // the paths to the statement after s
		branch := func(list []ast.Stmt, isCase bool) bool {
			e, b, ok := p.list(list, stepped, isCase || inSwitch)
			next = next.or(e)
			if isCase {
				next = next.or(b)
			} else {
				breaks = breaks.or(b)
			}
			return ok
		}
		skip := func() { next = next.or(reach{true, !stepped}) }
		switch s := s.(type) {
		case *ast.ReturnStmt:
			return reach{}, breaks, true
		case *ast.BranchStmt:
			switch {
			case s.Tok == token.CONTINUE:
				// One with a label can be of an outer loop: then this asks for more than it must.
				return reach{}, breaks, stepped
			case s.Tok == token.BREAK && s.Label == nil && inSwitch:
				return reach{}, breaks.or(reach{true, !stepped}), true
			}
			return reach{}, breaks, s.Tok == token.BREAK
		case *ast.BlockStmt:
			if !branch(s.List, false) {
				return reach{}, breaks, false
			}
		case *ast.IfStmt:
			if s.Init != nil && p.t.changesIn(s.Init, p.vars) || p.t.changesIn(s.Cond, p.vars) || !branch(s.Body.List, false) {
				return reach{}, breaks, false
			}
			if s.Else == nil {
				skip()
			} else if !branch([]ast.Stmt{s.Else}, false) {
				return reach{}, breaks, false
			}
		case *ast.SwitchStmt:
			if s.Init != nil && p.t.changesIn(s.Init, p.vars) || s.Tag != nil && p.t.changesIn(s.Tag, p.vars) {
				return reach{}, breaks, false
			}
			hasDefault := false
			for _, c := range s.Body.List {
				c := c.(*ast.CaseClause)
				hasDefault = hasDefault || c.List == nil
				for _, e := range c.List {
					if p.t.changesIn(e, p.vars) {
						return reach{}, breaks, false
					}
				}
				if !branch(c.Body, true) {
					return reach{}, breaks, false
				}
			}
			if !hasDefault {
				skip()
			}
		default:
			if p.step(s) {
				stepped = true
			} else if p.t.changesIn(s, p.vars) || jumpsOut(s) {
				return reach{}, breaks, false
			}
			skip()
		}
		if !next.some {
			return reach{}, breaks, true // no path gets to the statements after s
		}
		stepped = next.stepped()
	}
	return reach{true, !stepped}, breaks, true
}

// jumpsOut tells if s, a statement that pathCheck does not look into, can have a jump to a place
// out of it: a goto, or a break or a continue with a label.
func jumpsOut(s ast.Stmt) bool {
	found := false
	ast.Inspect(s, func(n ast.Node) bool {
		if b, ok := n.(*ast.BranchStmt); ok {
			_, loop := s.(*ast.ForStmt)
			_, rng := s.(*ast.RangeStmt)
			found = found || b.Label != nil || b.Tok == token.GOTO || !loop && !rng
		}
		_, lit := n.(*ast.FuncLit)
		return !found && !lit
	})
	return found
}
