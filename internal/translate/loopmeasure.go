package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// defaultMeasure gives the //lean:decreases of a counting loop that has none (issue #1829), as
// the text of a contract: for for …; i < e; i++ it is e - i, also with another constant step
// (i += 2), if the condition is i < e && …, or if the step is a statement of the body. Others:
//
//	for v > 9 { …; v /= 10 }          // v
//	for n != 0 { …; n /= 10 }         // the absolute value of n
//	for i < j { …; i, j = i+1, j-1 }  // j - i
//
// Lean proves it, as one that the user writes, so a wrong one gives a proof that fails, and not a false
// proof: i += 2 can wrap in Go, and then the loop may not end.
//
// If the body has more than one step, or none on some path, scanMeasure looks at each path.
//
// It gives "" in a declaration that no contract uses, if the package has contracts: such a
// declaration is left out if it does not translate. With a measure it would translate, and a
// package that passes check would then need an invariant for a loop that nobody asked about.
//
// It also gives "" if the proof would need an invariant that go2lean does not know: if the body can
// change i or something that e reads, or if e is not simple.
//
// abs tells that the measure is the absolute value of text. A contract has no expression for that.
func (t *translator) defaultMeasure(n ast.Node) (text string, abs bool) {
	fs, ok := n.(*ast.ForStmt)
	if !ok || t.cur != nil && t.scope.skippable(t.objOf(t.cur)) {
		return "", false
	}
	steps, rest := t.loopStep(fs)
	// Each part of a && b holds in the body, so one of them is enough.
	divided := ""
	for _, c := range conjuncts(fs.Cond) {
		text, abs := t.countMeasure(fs.Cond, c, steps, rest)
		switch {
		case abs:
			divided = text
		case text != "":
			return text, false
		}
	}
	// A proof by hand can be about the measure of another part, so the absolute value is the last.
	if text := t.scanMeasure(fs); text != "" {
		return text, false
	}
	return divided, divided != ""
}

// A varStep is a change of an integer variable by a positive constant k: op is + for v++, v += k
// and v = v + k, and - , / or >> for the others.
type varStep struct {
	op token.Token
	k  constant.Value
}

// stepsOf gives the steps of the variables that s changes, and nil if s does something else too.
func (t *translator) stepsOf(s ast.Stmt) map[types.Object]varStep {
	steps := map[types.Object]varStep{}
	add := func(x ast.Expr, op token.Token, k constant.Value) bool {
		id, ok := ast.Unparen(x).(*ast.Ident)
		if !ok || t.info.Uses[id] == nil || !isInteger(t.info.TypeOf(id)) || k == nil || constant.Sign(constant.ToInt(k)) <= 0 {
			return false
		}
		switch op {
		case token.ADD, token.SUB, token.SHR:
		case token.QUO:
			if constant.Compare(constant.ToInt(k), token.EQL, constant.MakeInt64(1)) {
				return false
			}
		default:
			return false
		}
		steps[t.info.Uses[id]] = varStep{op, k}
		return true
	}
	switch s := s.(type) {
	case *ast.IncDecStmt:
		op := token.ADD
		if s.Tok == token.DEC {
			op = token.SUB
		}
		if add(s.X, op, constant.MakeInt64(1)) {
			return steps
		}
	case *ast.AssignStmt:
		ops := map[token.Token]token.Token{token.ADD_ASSIGN: token.ADD, token.SUB_ASSIGN: token.SUB, token.QUO_ASSIGN: token.QUO, token.SHR_ASSIGN: token.SHR}
		if op, ok := ops[s.Tok]; ok {
			if add(s.Lhs[0], op, t.info.Types[s.Rhs[0]].Value) {
				return steps
			}
			return nil
		}
		if s.Tok != token.ASSIGN || len(s.Lhs) != len(s.Rhs) {
			return nil
		}
		for k, l := range s.Lhs {
			b, ok := ast.Unparen(s.Rhs[k]).(*ast.BinaryExpr)
			if !ok {
				return nil
			}
			x, ok := ast.Unparen(b.X).(*ast.Ident)
			id, ok2 := ast.Unparen(l).(*ast.Ident)
			if !ok || !ok2 || t.info.Uses[x] != t.info.Uses[id] || !add(l, b.Op, t.info.Types[b.Y].Value) {
				return nil
			}
		}
		return steps
	}
	return nil
}

// loopStep gives the steps that each pass of the loop runs one time, and the other
// statements of the body: the post statement, or a statement of the body itself if the loop has
// no post statement and no jump can go around it.
func (t *translator) loopStep(fs *ast.ForStmt) (map[types.Object]varStep, []ast.Stmt) {
	if fs.Post != nil {
		return t.stepsOf(fs.Post), fs.Body.List
	}
	jumps := false
	ast.Inspect(fs.Body, func(n ast.Node) bool {
		if b, ok := n.(*ast.BranchStmt); ok && b.Tok != token.BREAK {
			jumps = true
		}
		return !jumps
	})
	if jumps {
		return nil, nil
	}
	for k, s := range fs.Body.List {
		if steps := t.stepsOf(s); t.countsIn(fs.Cond, steps) {
			return steps, slices.Concat(fs.Body.List[:k], fs.Body.List[k+1:])
		}
	}
	return nil, nil
}

// countsIn tells if the condition compares a variable of steps.
func (t *translator) countsIn(cond ast.Expr, steps map[types.Object]varStep) bool {
	return slices.ContainsFunc(conjuncts(cond), func(c ast.Expr) bool {
		b, ok := ast.Unparen(c).(*ast.BinaryExpr)
		if !ok {
			return false
		}
		x, ok := ast.Unparen(b.X).(*ast.Ident)
		if !ok {
			return false
		}
		_, ok = steps[t.info.Uses[x]]
		return ok
	})
}

// countMeasure gives the measure of a loop whose condition whole has the part c, and whose
// passes have the steps and the statements body. abs is that of defaultMeasure.
func (t *translator) countMeasure(whole, c ast.Expr, steps map[types.Object]varStep, body []ast.Stmt) (text string, abs bool) {
	cond, ok := ast.Unparen(c).(*ast.BinaryExpr)
	if !ok {
		return "", false
	}
	i, ok := ast.Unparen(cond.X).(*ast.Ident)
	if !ok {
		return "", false
	}
	step, ok := steps[t.info.Uses[i]]
	if !ok {
		return "", false
	}
	reads := map[types.Object]bool{t.info.Uses[i]: true}
	if !t.simpleBound(cond.Y, reads) {
		return "", false
	}
	// The bound can have a step too, if it is a variable that goes toward i.
	for v := range reads {
		other, ok := steps[v]
		if !ok || v == t.info.Uses[i] {
			continue
		}
		j, isVar := ast.Unparen(cond.Y).(*ast.Ident)
		if !isVar || t.info.Uses[j] != v || !(step.op == token.ADD && other.op == token.SUB || step.op == token.SUB && other.op == token.ADD) {
			return "", false
		}
	}
	if t.changesIn(&ast.BlockStmt{List: body}, reads) || t.readsNode(cond.Y) && t.changesIn(whole, reads) {
		return "", false
	}
	text = types.ExprString(cond.Y)
	bound := t.info.Types[cond.Y].Value
	if bound != nil {
		// The condition of the model has the value, also for the len of an array.
		bound = constant.ToInt(bound)
		text = bound.ExactString()
	}
	e := "(" + text + ")"
	switch {
	case step.op == token.ADD && cond.Op == token.LSS:
		return e + " - " + i.Name, false
	case step.op == token.ADD && cond.Op == token.LEQ:
		return e + " - " + i.Name + " + 1", false
	case step.op == token.SUB && cond.Op == token.GTR:
		return i.Name + " - " + e, false
	case step.op == token.SUB && cond.Op == token.GEQ:
		return i.Name + " - " + e + " + 1", false
	case (step.op == token.QUO || step.op == token.SHR) && bound != nil:
		// v / k is less than v only if v is positive.
		sign := constant.Sign(bound)
		if cond.Op == token.GTR && sign >= 0 || cond.Op == token.GEQ && sign > 0 || cond.Op == token.NEQ && sign == 0 && isUnsignedInt(t.info.TypeOf(i)) {
			return i.Name, false
		}
		// Go rounds toward 0, so a negative v gets to 0 too. But -1 >> 1 is -1.
		if step.op == token.QUO && cond.Op == token.NEQ && sign == 0 {
			return i.Name, true
		}
	}
	return "", false
}

// readsNode tells if e reads a field through a pointer to a //lean:heap node. Only then can a call
// in the condition change the bound: splitConds has moved each other condition with a call that
// writes an argument into the body.
func (t *translator) readsNode(e ast.Expr) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		if x, ok := n.(ast.Expr); ok {
			ty := t.info.TypeOf(x)
			found = found || ty != nil && isHeapPtr(ty)
		}
		return !found
	})
	return found
}

// simpleBound tells if e is a constant, a variable, a field, len of one that is not a map (a
// proof does not know how a map grows), or a sum or a difference of these, and adds the
// variables in it to reads. The variable of the loop is not permitted.
func (t *translator) simpleBound(e ast.Expr, reads map[types.Object]bool) bool {
	e = ast.Unparen(e)
	if t.info.Types[e].Value != nil {
		return true
	}
	switch e := e.(type) {
	case *ast.Ident:
		v, ok := t.info.Uses[e].(*types.Var)
		if !ok || reads[v] && len(reads) == 1 || v.Parent() == t.pkg.Scope() {
			return false // another function can change a variable of the package
		}
		reads[v] = true
		return true
	case *ast.SelectorExpr:
		sel := t.info.Selections[e]
		return sel != nil && sel.Kind() == types.FieldVal && t.simpleBound(e.X, reads)
	case *ast.CallExpr:
		id, ok := ast.Unparen(e.Fun).(*ast.Ident)
		if len(e.Args) == 1 {
			if _, isMap := underlying(t.info.TypeOf(e.Args[0])).(*types.Map); isMap {
				return false
			}
		}
		return ok && id.Name == "len" && t.info.Types[id].IsBuiltin() && len(e.Args) == 1 && t.simpleBound(e.Args[0], reads)
	case *ast.BinaryExpr:
		return (e.Op == token.ADD || e.Op == token.SUB) && t.simpleBound(e.X, reads) && t.simpleBound(e.Y, reads)
	}
	return false
}

// changesIn tells if body can change one of vars: an assignment to it or to a field of it, its
// address, a method with a pointer receiver, or a pointer that a call gets. A write of an element
// (x[k] = v) does not change len(x).
func (t *translator) changesIn(body ast.Node, vars map[types.Object]bool) bool {
	return t.changesBut(body, vars, func(ast.Stmt) bool { return false })
}

// changesBut is changesIn without the statements that skip tells of.
func (t *translator) changesBut(body ast.Node, vars map[types.Object]bool, skip func(ast.Stmt) bool) bool {
	changes := false
	// root tells if e is one of vars, or a field of it.
	root := func(e ast.Expr) bool {
		for {
			switch x := ast.Unparen(e).(type) {
			case *ast.Ident:
				return vars[t.info.Uses[x]]
			case *ast.SelectorExpr:
				e = x.X
			case *ast.StarExpr:
				e = x.X
			default:
				return false
			}
		}
	}
	isPtr := func(ty types.Type) bool {
		if ty == nil {
			return false
		}
		_, ok := ty.Underlying().(*types.Pointer)
		return ok
	}
	ast.Inspect(body, func(n ast.Node) bool {
		if s, ok := n.(ast.Stmt); ok && skip(s) {
			return false
		}
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				changes = changes || root(l)
			}
			for _, r := range n.Rhs {
				changes = changes || isPtr(t.info.TypeOf(r)) && root(r) // a second name
			}
		case *ast.IncDecStmt:
			changes = changes || root(n.X)
		case *ast.RangeStmt:
			if n.Tok == token.ASSIGN {
				changes = changes || n.Key != nil && root(n.Key) || n.Value != nil && root(n.Value)
			}
		case *ast.UnaryExpr:
			changes = changes || n.Op == token.AND && root(n.X)
		case *ast.CallExpr:
			for _, a := range n.Args {
				changes = changes || isPtr(t.info.TypeOf(a)) && root(a)
			}
			if sel, ok := ast.Unparen(n.Fun).(*ast.SelectorExpr); ok && root(sel.X) {
				if s := t.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
					if r := s.Obj().(*types.Func).Type().(*types.Signature).Recv(); r != nil && isPtr(r.Type()) {
						changes = true
					}
				}
			}
		}
		return !changes
	})
	return changes
}

// isUnsignedInt tells if ty is an unsigned integer type.
func isUnsignedInt(ty types.Type) bool {
	b, ok := underlying(ty).(*types.Basic)
	return ok && b.Info()&types.IsUnsigned != 0
}
