package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// blockOp is a call that can block, or an operation that can panic, in the
// expressions of a statement.
type blockOp struct {
	path  []ast.Node // the nodes from the root of the expressions to it
	what  string
	block *types.Func // the function of a call that can block, or nil
}

// checkBlockOrder rejects each statement of a function with //lean:may_block
// that has a call that can block and another operation that can panic, if the
// language does not say which one is first (see the comment at the start of
// mayblock.go). It says so in two cases: one of them is a part of the other, as
// in f(xs[i]) and xs[f()], and they are on the two sides of && or ||.
func (t *translator) checkBlockOrder(fd *ast.FuncDecl) {
	check := func(exprs ...ast.Node) {
		var ops []blockOp
		for _, e := range exprs {
			ops = append(ops, t.blockOps(e)...)
		}
		for _, c := range ops {
			if c.block == nil {
				continue
			}
			for _, p := range ops {
				if ordered(c.path, p.path) {
					continue
				}
				t.unsupportedFix(c.path[len(c.path)-1], "a call that can block in a statement with another operation that can panic",
					c.block.Name()+" has "+mayBlockDirective+", and the statement also has "+p.what+": Go does not say which one is first, so the program can panic where the model waits for the call (issue #1140)",
					"Make the call in a statement of its own: v := "+c.block.Name()+"(…)")
				return
			}
		}
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false // no call in it can block (blockingUse)
		case *ast.AssignStmt, *ast.IncDecStmt, *ast.ExprStmt, *ast.ReturnStmt, *ast.SendStmt, *ast.GoStmt, *ast.DeferStmt, *ast.ValueSpec:
			check(n)
		case *ast.IfStmt:
			check(n.Cond)
		case *ast.ForStmt:
			if n.Cond != nil {
				check(n.Cond)
			}
		case *ast.RangeStmt:
			parts := []ast.Node{n.X}
			for _, e := range []ast.Expr{n.Key, n.Value} {
				if e != nil {
					parts = append(parts, e)
				}
			}
			check(parts...)
		case *ast.SwitchStmt:
			// The model can compute the expressions of a case together.
			var parts []ast.Node
			if n.Tag != nil {
				parts = append(parts, n.Tag)
			}
			for _, c := range n.Body.List {
				for _, e := range c.(*ast.CaseClause).List {
					parts = append(parts, e)
				}
			}
			check(parts...)
		}
		return true
	})
}

// ordered says that Go and the model do the operations with these paths in
// one order.
func ordered(a, b []ast.Node) bool {
	i := 0
	for i < len(a) && i < len(b) && a[i] == b[i] {
		i++
	}
	if i == len(a) || i == len(b) {
		return true // one is a part of the other
	}
	if i == 0 {
		return false
	}
	e, ok := a[i-1].(*ast.BinaryExpr)
	return ok && (e.Op == token.LAND || e.Op == token.LOR)
}

// blockOps gives the calls that can block and the operations that can panic
// in the node. Each call can panic, also one of the library.
func (t *translator) blockOps(root ast.Node) []blockOp {
	var ops []blockOp
	var stack []ast.Node
	add := func(what string, below ...ast.Node) {
		ops = append(ops, blockOp{path: append(append([]ast.Node{}, stack...), below...), what: what})
	}
	isPtr := func(e ast.Expr) bool {
		_, ok := t.info.TypeOf(e).Underlying().(*types.Pointer)
		return ok
	}
	divides := func(op token.Token, y ast.Expr) {
		tv := t.info.Types[y]
		b, ok := tv.Type.Underlying().(*types.Basic)
		switch op {
		case token.QUO, token.REM:
			if ok && b.Info()&types.IsInteger == 0 {
				return
			}
			if tv.Value == nil {
				add("a division")
			}
		case token.SHL, token.SHR:
			if tv.Value == nil && !(ok && b.Info()&types.IsUnsigned != 0) {
				add("a shift")
			}
		}
	}
	ast.Inspect(root, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if e, ok := n.(ast.Expr); ok {
			if tv := t.info.Types[e]; tv.Value != nil || tv.IsType() {
				return false
			}
		}
		if _, ok := n.(*ast.FuncLit); ok {
			return false
		}
		stack = append(stack, n)
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				if ix, ok := ast.Unparen(l).(*ast.IndexExpr); ok {
					if _, ok := t.info.TypeOf(ix.X).Underlying().(*types.Map); ok {
						add("a write to a map", l)
					}
				}
			}
		case *ast.IndexExpr:
			if isPtr(n.X) {
				add("a use of a pointer to an array", n.X)
			}
			switch t.info.TypeOf(n.X).Underlying().(type) {
			case *types.Signature:
			case *types.Map: // an interface key is an error for each map
			case *types.Array:
				if t.info.Types[n.Index].Value == nil {
					add("an index")
				}
			default:
				add("an index")
			}
		case *ast.SliceExpr:
			if isPtr(n.X) {
				add("a use of a pointer to an array", n.X)
			}
			if n.Low != nil || n.High != nil {
				add("a slice expression")
			}
		case *ast.StarExpr:
			add("a use of a pointer")
		case *ast.SelectorExpr:
			if t.selectorPanics(n) {
				add("a use of the pointer or the interface " + types.ExprString(n.X))
			}
		case *ast.TypeAssertExpr:
			if n.Type != nil {
				add("a type assertion")
			}
		case *ast.UnaryExpr:
			if n.Op == token.ARROW {
				add("a receive")
			}
		case *ast.BinaryExpr:
			divides(n.Op, n.Y)
			if (n.Op == token.EQL || n.Op == token.NEQ) && !t.info.Types[n.X].IsNil() && !t.info.Types[n.Y].IsNil() &&
				(hasInterface(t.info.TypeOf(n.X)) || hasInterface(t.info.TypeOf(n.Y))) {
				add("a comparison of interfaces")
			}
		case *ast.CallExpr:
			if t.info.Types[n.Fun].IsType() {
				to := t.info.TypeOf(n.Fun).Underlying()
				if p, ok := to.(*types.Pointer); ok {
					to = p.Elem().Underlying()
				}
				if _, ok := to.(*types.Array); ok {
					add("a conversion to an array")
				}
				break
			}
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok {
				if b, ok := t.info.Uses[id].(*types.Builtin); ok {
					switch b.Name() {
					case "make", "close", "panic", "delete":
						add("a call of " + b.Name())
					}
					break
				}
			}
			fn := t.callee(n)
			if fn == nil {
				add("a call of a function value", n.Fun)
			}
			add("another call")
			if t.mayBlock(fn) {
				ops[len(ops)-1].block = fn
			}
		}
		return true
	})
	return ops
}

// selectorPanics says that x.f reads through a pointer or an interface that
// can be nil. For a method it is so if Go must have the value of the receiver
// or of an embedded field to make the call.
func (t *translator) selectorPanics(e *ast.SelectorExpr) bool {
	s := t.info.Selections[e]
	if s == nil {
		return false // a name of another package
	}
	_, ptr := s.Recv().Underlying().(*types.Pointer)
	if s.Kind() == types.FieldVal {
		return ptr || s.Indirect()
	}
	if types.IsInterface(s.Recv()) {
		return true
	}
	sig, ok := s.Obj().Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return true
	}
	_, toPtr := types.Unalias(sig.Recv().Type()).(*types.Pointer)
	return len(s.Index()) > 1 || ptr && !toPtr
}

// hasInterface says that a value of the type can have an interface in it, so
// a comparison of it can panic.
func hasInterface(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Interface: // also a type parameter
		return true
	case *types.Array:
		return hasInterface(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if hasInterface(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}
