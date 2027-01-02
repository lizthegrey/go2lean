package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"math"
)

// scanMeasure gives the measure of a loop that scans: each path of the body to the next pass
// has a step and no other change, and each other path leaves the loop.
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
		delta := func(s ast.Stmt) (int64, bool) {
			steps := t.stepsOf(s)
			for o := range steps {
				if o != v && reads[o] {
					return 0, false
				}
			}
			step, ok := steps[v]
			if !ok || step.op != token.ADD && step.op != token.SUB {
				return 0, false
			}
			k, exact := constant.Int64Val(constant.ToInt(step.k))
			if step.op != op {
				k = -k
			}
			return k, exact && max(k, -k) < 1<<32 // so that no sum wraps
		}
		inner := map[*ast.ForStmt]innerMove{}
		if (&pathCheck{t, delta, reads, func(s *ast.ForStmt) bool {
			m, ok := t.movesInner(s, i, op, delta, reads)
			inner[s] = m
			return ok
		}}).loop(fs) {
			if t.innerMoves == nil {
				t.innerMoves = map[*ast.ForStmt]innerMove{}
			}
			maps.Copy(t.innerMoves, inner)
			text, _ := t.countMeasure(fs.Cond, c, map[types.Object]varStep{v: {op, constant.MakeInt64(1)}}, nil)
			return text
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
		cut := func(s ast.Stmt) (int64, bool) {
			x := t.cutOf(s)
			return 1, x != nil && t.info.Uses[x] == v
		}
		// The variable must be one of the code around the loop.
		if v.Pos() < fs.Body.Pos() && (&pathCheck{t, cut, reads, nil}).loop(fs) {
			return "len(" + id.Name + ")"
		}
	}
	return ""
}

// An innerMove is an inner loop that changes the index i of an outer loop only with steps
// toward the bound. In each pass i is short of the bounds of the condition at the start, so at the
// end of the loop it is not more than the steps of one pass past them, or still what it was.
type innerMove struct {
	i     *ast.Ident
	up    bool
	facts []string // where i is after a pass, as the text of contracts
}

// movesInner gives the move of i by the inner loop fs, where delta gives the steps of i, and op is
// their direction. vars are i and the variables of the bound of the outer loop.
func (t *translator) movesInner(fs *ast.ForStmt, i *ast.Ident, op token.Token, delta func(ast.Stmt) (int64, bool), vars map[types.Object]bool) (innerMove, bool) {
	v := t.info.Uses[i]
	// sum is that of all steps of a pass. A step in a loop in fs can run many times.
	sum, known := int64(0), true
	step := func(s ast.Stmt) bool {
		switch s.(type) {
		case *ast.ForStmt, *ast.RangeStmt:
			known = known && (s == ast.Stmt(fs) || !t.changesIn(s, vars))
		}
		k, ok := delta(s)
		sum += k
		return ok && k > 0
	}
	if t.changesBut(fs, vars, step) || !known {
		return innerMove{}, false
	}
	m := innerMove{i: i, up: op == token.ADD}
	for _, c := range conjuncts(fs.Cond) {
		cond, ok := ast.Unparen(c).(*ast.BinaryExpr)
		if !ok {
			continue
		}
		x, ok := ast.Unparen(cond.X).(*ast.Ident)
		if !ok || t.info.Uses[x] != v {
			continue
		}
		past := sum
		switch {
		case m.up && cond.Op == token.LSS, !m.up && cond.Op == token.GTR:
			past--
		case m.up && cond.Op == token.LEQ, !m.up && cond.Op == token.GEQ:
		default:
			continue
		}
		reads := map[types.Object]bool{v: true}
		if !t.simpleBound(cond.Y, reads) || t.changesBut(fs, reads, func(s ast.Stmt) bool {
			_, ok := delta(s)
			return ok
		}) {
			continue
		}
		bound := types.ExprString(cond.Y)
		if c := t.info.Types[cond.Y].Value; c != nil {
			bound = constant.ToInt(c).ExactString()
		}
		if m.up {
			m.facts = append(m.facts, fmt.Sprintf("%s <= (%s) + %d", i.Name, bound, past))
		} else {
			m.facts = append(m.facts, fmt.Sprintf("%s >= (%s) - %d", i.Name, bound, past))
		}
	}
	// Without a bound nothing says that i does not wrap.
	return m, len(m.facts) > 0
}

// innerInvariant writes the value of the index before the loop to a name, and gives the
// invariants that say where the index is. Lean proves them.
func (f *funcCtx) innerInvariant(m innerMove, pos token.Pos) []string {
	t := f.t
	name := f.names[t.info.Uses[m.i]]
	if name == "" {
		return nil
	}
	var facts []string
	for _, text := range m.facts {
		// A contract cannot read each bound.
		before := len(t.errs)
		fact := f.specExpr(directive{kind: "invariant", text: text, pos: m.i.Pos()}, pos, nil, false)
		if len(t.errs) == before {
			facts = append(facts, fact)
		}
		t.errs = t.errs[:before]
	}
	start := f.tmp("start")
	f.line(f.loopInd, "-- go2lean supplies the invariants about "+start+", for the measure of the outer loop.")
	f.line(f.loopInd, fmt.Sprintf("let %s := %s", start, name))
	val := func(s string) string {
		if isUnsignedInt(t.info.TypeOf(m.i)) {
			return "(" + s + ".toNat : Int)"
		}
		return s + ".toInt"
	}
	from, to := val(start), val(name)
	if !m.up {
		from, to = to, from
	}
	invs := []string{fmt.Sprintf("(%s ≤ %s)", from, to)}
	for _, fact := range facts {
		invs = append(invs, fmt.Sprintf("(%s ∨ %s = %s)", fact, val(name), val(start)))
	}
	return invs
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

// A pathCheck looks at the paths of the body of a loop. step gives the number that a step goes forward,
// or back if it is less than 0, and false for another statement.
type pathCheck struct {
	t    *translator
	step func(ast.Stmt) (int64, bool)
	vars map[types.Object]bool
	// inner tells if an inner loop changes vars only with steps that p knows. It can be nil.
	inner func(*ast.ForStmt) bool
}

// loop tells if each pass of fs that gets to the next one has a step.
func (p *pathCheck) loop(fs *ast.ForStmt) bool {
	at := int64(0)
	if fs.Post != nil {
		k, ok := p.step(fs.Post)
		if !ok && p.t.changesIn(fs.Post, p.vars) {
			return false
		}
		at = k
	}
	end, _, ok := p.list(fs.Body.List, at, false)
	return ok && end.good()
}

// lost is the progress of a path with a change of vars that is not a step: a later step does not
// help, as each step is less than 1<<32.
const lost = math.MinInt64 / 2

// A reach is a set of paths that get to one place: if there are some, and the least progress of them,
// the sum of the steps.
type reach struct {
	some  bool
	least int64
}

// good tells if each path goes forward.
func (r reach) good() bool { return !r.some || r.least > 0 }

func (r reach) or(o reach) reach {
	switch {
	case !r.some:
		return o
	case !o.some:
		return r
	}
	return reach{true, min(r.least, o.least)}
}

// list looks at the paths through stmts, where at is the progress of the paths to them. end
// are the paths that get to their end, and breaks those that get to a break of the switch around
// them. ok is false if a path gets to the next pass and is not good, or if p does not know. A path
// that leaves the loop can do anything.
func (p *pathCheck) list(stmts []ast.Stmt, at int64, inSwitch bool) (end, breaks reach, ok bool) {
	for _, s := range stmts {
		next := reach{} // the paths to the statement after s
		branch := func(list []ast.Stmt, isCase bool) bool {
			e, b, ok := p.list(list, at, isCase || inSwitch)
			next = next.or(e)
			if isCase {
				next = next.or(b)
			} else {
				breaks = breaks.or(b)
			}
			return ok
		}
		skip := func() { next = next.or(reach{true, at}) }
		look := func(n ast.Node) {
			if p.t.changesIn(n, p.vars) {
				at = lost
			}
		}
		switch s := s.(type) {
		case *ast.ReturnStmt:
			return reach{}, breaks, true
		case *ast.BranchStmt:
			switch {
			case s.Tok == token.CONTINUE:
				// One with a label can be of an outer loop: then this asks for more than it must.
				return reach{}, breaks, at > 0
			case s.Tok == token.BREAK && s.Label == nil && inSwitch:
				return reach{}, breaks.or(reach{true, at}), true
			}
			return reach{}, breaks, s.Tok == token.BREAK
		case *ast.BlockStmt:
			if !branch(s.List, false) {
				return reach{}, breaks, false
			}
		case *ast.IfStmt:
			if s.Init != nil {
				look(s.Init)
			}
			look(s.Cond)
			if !branch(s.Body.List, false) {
				return reach{}, breaks, false
			}
			if s.Else == nil {
				skip()
			} else if !branch([]ast.Stmt{s.Else}, false) {
				return reach{}, breaks, false
			}
		case *ast.SwitchStmt:
			if s.Init != nil {
				look(s.Init)
			}
			if s.Tag != nil {
				look(s.Tag)
			}
			hasDefault := false
			for _, c := range s.Body.List {
				for _, e := range c.(*ast.CaseClause).List {
					look(e)
				}
			}
			for _, c := range s.Body.List {
				c := c.(*ast.CaseClause)
				hasDefault = hasDefault || c.List == nil
				if !branch(c.Body, true) {
					return reach{}, breaks, false
				}
			}
			if !hasDefault {
				skip()
			}
		default:
			if jumpsOut(s) {
				return reach{}, breaks, false
			}
			fs, isFor := s.(*ast.ForStmt)
			k, isStep := p.step(s)
			switch {
			case isStep:
				at += k
			case isFor && p.inner != nil && p.t.changesIn(s, p.vars) && p.inner(fs):
				// It can have no pass, so it is not a step.
			default:
				look(s)
			}
			skip()
		}
		if !next.some {
			return reach{}, breaks, true // no path gets to the statements after s
		}
		at = next.least
	}
	return reach{true, at}, breaks, true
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
