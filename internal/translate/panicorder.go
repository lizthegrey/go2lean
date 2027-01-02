package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// The order of a panic and a call in one expression (issue #1855).
//
// Go runs the calls in an expression first, and then reads through a pointer, indexes or
// divides in the other operands: with a nil p, p.n + f() runs f and then panics. The model
// goes from left to right, and does not run f. It makes no difference if f returns or
// panics, because the function panics in both, and a proof knows nothing of the state after
// a panic. But if f ends the program, or does not end, Go never panics.
//
// A proof that the function does not panic excludes the operand, so this matters only where
// a proof tolerates a panic (toleratesPanic). checkPanicOrder refuses it there, and refuses
// a use of a function that reaches one. The Go specification does not fix the order, so the
// model does not have the order of the compiler.

// panicOrder is an operand that can panic, with a call to the right of it, in one
// expression, that need not return.
type panicOrder struct {
	operand, call ast.Expr
}

// checkPanicOrder rejects the operands of panicOrders in a function whose proof tolerates a
// panic, and the uses of a function that reaches one.
func (f *funcCtx) checkPanicOrder() {
	t := f.t
	with := t.toleratesPanic(f.fd)
	if with == "" {
		return
	}
	if t.readsAfterPanic(f.fd) == "" && docHas(f.fd.Doc, mayBlockDirective) {
		return // the contract permits an exit, and a call that does not end
	}
	t.orderTainted()
	const why = "Go runs the call before the operand panics, and the model does not, so a contract could be proved of a call that ends the program or does not end (issue #1855)"
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		for _, o := range t.panicOrders(n) {
			t.unsupportedFix(o.operand, "an operand that can panic, before a call that need not return, in a function with "+with,
				"the operand "+types.ExprString(o.operand)+" can panic, and the call in "+types.ExprString(o.call)+" need not return: "+why,
				"Put the operand or the call in a statement of its own before this one")
		}
		for _, u := range t.capUsesIn(n) {
			if t.inTaint(t.orderTaint, func(m *depModel) map[string]bool { return m.orderTaint }, u) {
				t.unsupportedFix(n, "a use of "+u.Name()+" in a function with "+with+", which reaches an operand that can panic before a call that need not return",
					u.Name()+" (or a function that it uses) has such an operand: "+why,
					"In the function with the operand, put the operand or the call in a statement of its own before that one")
				break
			}
		}
		return true
	})
}

// orderTainted computes, once, the functions of the package that reach code that need not
// return (stopTaint), and those that reach an operand of panicOrders (orderTaint). See
// taintFrom.
func (t *translator) orderTainted() {
	if t.stopTaint != nil {
		return
	}
	t.recTainted()
	t.stopTaint = t.taintFrom(func(n ast.Node) bool {
		fd, ok := n.(*ast.FuncDecl)
		return ok && t.rec[t.funcObj(fd)] != nil || t.hasStop(n)
	}, func(u types.Object) bool {
		return t.recDepTainted(u) || t.inTaint(nil, func(m *depModel) map[string]bool { return m.stopTaint }, u)
	})
	t.eachFunc(func(_ *ast.FuncDecl, fn *types.Func) {
		if t.opaqueStop(fn) {
			t.stopTaint[fn] = true
		}
	})
	t.orderTaint = t.taintFrom(func(n ast.Node) bool {
		found := false
		ast.Inspect(n, func(n ast.Node) bool {
			found = found || len(t.panicOrders(n)) > 0
			return !found
		})
		return found
	}, func(u types.Object) bool {
		return t.inTaint(nil, func(m *depModel) map[string]bool { return m.orderTaint }, u)
	})
}

// inTaint tells whether u is in own, a set of taintFrom, or, for a function of another
// package of the program, in the set dep of the model of that package.
func (t *translator) inTaint(own map[types.Object]bool, dep func(*depModel) map[string]bool, u types.Object) bool {
	if u.Pkg() == nil || u.Pkg() == t.pkg {
		return own[u]
	}
	m := t.capDepModel(u)
	return m != nil && dep(m)[funcKey(u.(*types.Func))]
}

// stopFuncs are the functions and the methods of the standard library that do not return.
var stopFuncs = map[string]bool{
	"os.Exit": true, "syscall.Exit": true, "runtime.Goexit": true,
	"flag.Parse": true, "log.Fatal": true, "log.Fatalf": true, "log.Fatalln": true,
}

// hasStop tells whether n itself has code that need not return: an exit, a loop that is
// not a range of a value or a number and does not count to a fixed bound, a goto, a wait, or a call of a function value, which
// can be each function. It does not look into the functions that n calls: see stopTaint.
func (t *translator) hasStop(n ast.Node) bool {
	fd, _ := n.(*ast.FuncDecl)
	found := false
	ast.Inspect(n, func(n ast.Node) bool {
		if n != nil && slices.ContainsFunc(t.capUsesIn(n), t.opaqueStop) {
			found = true
		}
		switch n := n.(type) {
		case *ast.ForStmt:
			found = found || fd == nil || !t.countingLoop(n) || !t.fixedBound(fd, n.Cond)
		case *ast.SelectStmt, *ast.SendStmt:
			found = true
		case *ast.RangeStmt:
			switch t.typeOf(n.X).Underlying().(type) {
			case *types.Chan, *types.Signature:
				found = true
			}
		case *ast.BranchStmt:
			found = found || n.Tok == token.GOTO
		case *ast.UnaryExpr:
			found = found || n.Op == token.ARROW
		case *ast.Ident:
			if fn, ok := t.info.Uses[n].(*types.Func); ok && fn.Pkg() != nil {
				found = found || stopFuncs[fn.Pkg().Path()+"."+fn.Name()] || fn.Pkg().Path() == "sync"
			}
		case *ast.CallExpr:
			found = found || t.callee(n) == nil && !t.builtinOrConversion(n)
		}
		return !found
	})
	return found
}

// fixedBound tells whether the bound of cond, the condition i < b or i > b of a countingLoop in
// fd, has one value while the loop runs. countingLoop is a rule for a function that writes no
// memory. So b has only constants, local integers, and lengths of local slices, strings and
// arrays, and fd assigns none of these variables and takes no address of one.
func (t *translator) fixedBound(fd *ast.FuncDecl, cond ast.Expr) bool {
	fixed := func(e ast.Expr) types.Type {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return nil
		}
		v, ok := t.info.Uses[id].(*types.Var)
		if !ok || v.Parent() == nil || v.Parent() == t.pkg.Scope() || t.assignsVar(fd.Body, v) {
			return nil
		}
		return v.Type().Underlying()
	}
	var bound func(e ast.Expr) bool
	bound = func(e ast.Expr) bool {
		if t.info.Types[e].Value != nil {
			return true
		}
		switch e := ast.Unparen(e).(type) {
		case *ast.Ident:
			_, ok := fixed(e).(*types.Basic)
			return ok
		case *ast.BinaryExpr:
			return bound(e.X) && bound(e.Y)
		case *ast.CallExpr:
			if !isBuiltinCall(t.info, e, "len") || len(e.Args) != 1 {
				return false
			}
			switch fixed(e.Args[0]).(type) {
			case *types.Basic, *types.Slice, *types.Array:
				return true
			}
		}
		return false
	}
	return bound(ast.Unparen(cond).(*ast.BinaryExpr).Y)
}

// opaqueStop tells whether u is a function of the package whose body the model does not have
// (see declGraph), and whose contract does not say that each call of it returns or panics.
func (t *translator) opaqueStop(u types.Object) bool {
	fn, ok := u.(*types.Func)
	if !ok || fn.Pkg() != t.pkg {
		return false
	}
	fd := t.declOf(fn)
	if fd == nil || fd.Body != nil && !docHas(fd.Doc, "//lean:trusted") && t.defDirective(fd) == nil {
		return false
	}
	return docHas(fd.Doc, "//lean:requires") || docHas(fd.Doc, "//lean:may_panic") || docHas(fd.Doc, "//lean:may_block")
}

// builtinOrConversion tells whether c is a conversion or a call of a builtin function.
func (t *translator) builtinOrConversion(c *ast.CallExpr) bool {
	tv := t.info.Types[ast.Unparen(c.Fun)]
	return tv.IsType() || tv.IsBuiltin()
}

// needNotReturn tells whether e has a call that need not return.
func (t *translator) needNotReturn(e ast.Expr) bool {
	found := t.hasStop(e)
	if !found {
		ast.Inspect(e, func(n ast.Node) bool {
			for _, u := range t.capUsesIn(n) {
				found = found || t.recDepTainted(u) || t.inTaint(t.stopTaint, func(m *depModel) map[string]bool { return m.stopTaint }, u)
			}
			return !found
		})
	}
	return found
}

// panicOrders gives the operands of n that can panic and have a call to the right of them,
// in another operand of n, that need not return.
func (t *translator) panicOrders(n ast.Node) []panicOrder {
	ops := t.operands(n)
	var out []panicOrder
	for i, e := range ops {
		if i == len(ops)-1 || !t.operandPanics(e) {
			continue
		}
		if j := slices.IndexFunc(ops[i+1:], t.needNotReturn); j >= 0 {
			out = append(out, panicOrder{e, ops[i+1+j]})
		}
	}
	return out
}

// operands gives the operands of n, from left to right. Those of && and || are not
// here, because Go evaluates one after the other. Nor is the left side of an assignment of one
// value, unless it writes a //lean:heap node: the model, as Go, runs the right side first.
func (t *translator) operands(n ast.Node) []ast.Expr {
	var out []ast.Expr
	switch n := n.(type) {
	case *ast.CallExpr:
		if !t.info.Types[ast.Unparen(n.Fun)].IsType() {
			fun := n.Fun
			if sel, ok := ast.Unparen(fun).(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil && types.IsInterface(t.typeOf(sel.X)) {
				fun = sel.X // Go and the model run the arguments before they look for the method
			}
			out = append([]ast.Expr{fun}, n.Args...)
		}
	case *ast.BinaryExpr:
		if n.Op != token.LAND && n.Op != token.LOR {
			out = []ast.Expr{n.X, n.Y}
		}
	case *ast.IndexExpr:
		out = []ast.Expr{n.X, n.Index}
	case *ast.SliceExpr:
		for _, e := range []ast.Expr{n.X, n.Low, n.High, n.Max} {
			if e != nil {
				out = append(out, e)
			}
		}
	case *ast.CompositeLit:
		for _, e := range n.Elts {
			if kv, ok := e.(*ast.KeyValueExpr); ok {
				if _, isStruct := t.typeOf(n).Underlying().(*types.Struct); !isStruct {
					out = append(out, kv.Key)
				}
				e = kv.Value
			}
			out = append(out, e)
		}
	case *ast.ReturnStmt:
		out = n.Results
	case *ast.ValueSpec:
		out = n.Values
	case *ast.SendStmt:
		out = []ast.Expr{n.Chan, n.Value}
	case *ast.AssignStmt:
		if n.Tok != token.ASSIGN && n.Tok != token.DEFINE {
			return []ast.Expr{n.Lhs[0], n.Rhs[0]}
		}
		for _, e := range n.Lhs {
			if tn, _ := t.heapWriteTarget(ast.Unparen(e)); tn == nil && len(n.Lhs) == 1 {
				continue
			}
			switch x := ast.Unparen(e).(type) {
			case *ast.IndexExpr:
				out = append(out, x.X, x.Index)
			case *ast.SelectorExpr:
				if t.info.Selections[x] != nil {
					out = append(out, x.X)
				}
			case *ast.StarExpr:
				out = append(out, x.X)
			}
		}
		out = append(out, n.Rhs...)
	}
	return out
}

// operandPanics tells whether Go can panic in e after it runs the calls to the right of e.
// An operation in a call of a function of the program is not such a place: Go runs the call,
// and all that it needs, before the calls to the right. The compiler can have a function of
// the standard library as an instruction.
func (t *translator) operandPanics(e ast.Expr) bool {
	return slices.ContainsFunc(t.blockOps(e), func(op blockOp) bool {
		if c, ok := op.path[len(op.path)-1].(*ast.CallExpr); ok && !t.builtinOrConversion(c) {
			return false // the call itself
		}
		return !slices.ContainsFunc(op.path, func(n ast.Node) bool {
			c, ok := n.(*ast.CallExpr)
			if !ok || t.builtinOrConversion(c) {
				return false
			}
			fn := t.callee(c)
			return fn == nil || fn.Pkg() == nil || fn.Pkg() == t.pkg || t.isDep(fn.Pkg())
		})
	})
}
