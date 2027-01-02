package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// The argument of panic in a concurrent program (issue #1234).
//
// The value of a panic is not in the model. But Go computes the argument first:
// panic(n.Add(1)) changes n, panic(<-ch) can wait forever, and a read of shared
// memory in the argument can be a data race. So the model does these, and then
// panics.
//
// A text that the argument builds is not a value of the model (sysunknown.go),
// so only the operands of fmt.Sprintf, of err.Error() and of s + t count: a program that builds a
// text only for a panic has no unknown text.

// panicArg translates what the computation of the argument e of a panic does.
func (sf *sysFunc) panicArg(e ast.Expr, at ast.Node) {
	t := sf.t
	e = ast.Unparen(e)
	if tv := t.info.Types[e]; tv.Value != nil || tv.IsNil() || tv.IsType() {
		return
	}
	switch x := e.(type) {
	case *ast.BinaryExpr:
		if x.Op == token.ADD && sysIsString(t.info.TypeOf(x)) {
			sf.panicArg(x.X, at)
			sf.panicArg(x.Y, at)
			return
		}
	case *ast.UnaryExpr:
		if _, lit := ast.Unparen(x.X).(*ast.CompositeLit); lit && x.Op == token.AND {
			sf.panicArg(x.X, at)
			return
		}
	case *ast.CompositeLit:
		_, isMap := t.info.TypeOf(x).Underlying().(*types.Map)
		for _, el := range x.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				if isMap {
					sf.panicArg(kv.Key, at)
				}
				el = kv.Value
			}
			sf.panicArg(el, at)
		}
		return
	case *ast.CallExpr:
		if t.info.Types[x.Fun].IsType() { // a conversion
			sf.panicArg(x.Args[0], at)
			return
		}
		if sel, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok && sel.Sel.Name == "Error" && len(x.Args) == 0 && sysError(t.info.TypeOf(sel.X)) {
			// The errors of the model are those of context and built ones, and
			// ctxTypes rejects a type of the program with an Error method. So the
			// method does nothing, and for a nil error it panics too.
			sf.panicArg(sel.X, at)
			return
		}
		fn := t.callee(x)
		if t.sysTextFunc(x) == "text" || fn != nil && fn.FullName() == "errors.Join" {
			for _, a := range x.Args {
				sf.panicArg(a, at)
			}
			return
		}
	}
	if !sf.does(e) {
		return // only locals: Go does nothing that another goroutine can see
	}
	if !t.sysText && t.sysBuildsText([]*ast.FuncDecl{{Body: &ast.BlockStmt{List: []ast.Stmt{&ast.ExprStmt{X: e}}}}}, nil, false) {
		sf.errorf(e, "a string or an error that the argument of panic builds and gives to a function or an operation (give it to a variable first)")
		return
	}
	sf.discard(e, at)
}

// does tells if the computation of e reads shared memory, or has a call, a
// receive or an atomic operation.
func (sf *sysFunc) does(e ast.Expr) bool {
	x := (&sysOrder{sf: sf}).expr(e)
	found := x.read || x.op
	ast.Inspect(e, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok && !sf.t.info.Types[c.Fun].IsType() {
			_, builtin := sf.t.info.Uses[identOf(c.Fun)].(*types.Builtin)
			found = found || !builtin
		}
		return !found
	})
	return found
}
