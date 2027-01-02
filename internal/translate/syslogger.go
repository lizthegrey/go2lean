package translate

import (
	"fmt"
	"go/ast"
	"go/types"
)

// A *log.Logger in a concurrent program (issue #928).
//
// A logger is an integer of the model: 0 is nil, and log.New gives each logger a
// number of its own (the address of a new cell that nothing uses, which is not 0). So == is exact,
// and a method of a nil logger panics, as in Go.
//
// The output is not in the model, so the writer must be one whose Write changes no
// memory of the program and does not wait for it: os.Stdout, os.Stderr or
// io.Discard, which the program does not assign (httpEnvChanges, at each output). No logger of a
// program can get another writer, as SetOutput and each other method than Print,
// Printf and Println are errors. The mutex of a logger puts an order between two
// calls in Go and not in the model: so the model can have a race that Go does not
// have, and not the other way.

// sysLogger says that the type is *log.Logger.
func sysLogger(ty types.Type) bool {
	p, ok := types.Unalias(ty).(*types.Pointer)
	return ok && isLogger(p.Elem())
}

// isLogger says that the type is log.Logger.
func isLogger(ty types.Type) bool {
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "log" && n.Obj().Name() == "Logger"
}

// loggerWriter says that the expression is os.Stdout, os.Stderr or io.Discard.
func (t *translator) loggerWriter(e ast.Expr) bool {
	var id *ast.Ident
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		id = e
	case *ast.SelectorExpr:
		id = e.Sel
	default:
		return false
	}
	v, ok := t.info.Uses[id].(*types.Var)
	return isHTTPStream(t.info, id) ||
		ok && v.Pkg() != nil && v.Pkg().Path() == "io" && v.Parent() == v.Pkg().Scope() && v.Name() == "Discard"
}

// loggerCall translates log.New, and a call statement of Print, Printf or Println
// of a *log.Logger.
func (sf *sysFunc) loggerCall(c *ast.CallExpr, stmt bool) (string, bool) {
	t := sf.t
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "log" {
		return "", false
	}
	if fn.FullName() == "log.New" && len(c.Args) == 3 {
		if !t.loggerWriter(c.Args[0]) {
			sf.errorf(c.Args[0], "a writer of log.New other than os.Stdout, os.Stderr and io.Discard (its Write can wait or change memory, and the model does not have it)")
			sf.insideExpr(c.Args[0])
		}
		// The prefix and the flags are not in the model, but what Go does to
		// compute them is.
		sf.expr(c.Args[1])
		sf.expr(c.Args[2])
		dst := sf.tmp()
		sf.emit(c, fmt.Sprintf(".alloc %d [(.lit 0)]", dst))
		return fmt.Sprintf("(.var %d)", dst), true
	}
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || !stmt || !sysLogger(t.info.TypeOf(sel.X)) {
		return "", false
	}
	switch fn.Name() {
	case "Print", "Printf", "Println":
	default:
		return "", false
	}
	l := sf.expr(sel.X)
	sf.textArgs(c, "log")
	// Go computes the arguments, and then the method reads the logger.
	sf.check(c, "(.not (.eq "+l+" (.lit 0)))")
	return "", true
}
