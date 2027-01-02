package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"slices"
)

// Waits for a time in a concurrent program (issue #710).
//
// The model has no real time: the wait of time.Sleep(d), and of a receive from
// time.After(d), can end in each state after it starts. So the model has each
// schedule of Go, and more: a wait of 1 second can end after one of 3 seconds.
//
// Such a wait is a receive from channel 0. That channel is closed (see
// systemDecl), so the receive is always ready, and it is a step: a loop that only
// waits is a cycle of the model. The wait always ends, as in Go, so a program in
// which a goroutine waits for a time is not a deadlock.
//
// The channel of time.After gives one value. Channel 0 gives one at each receive,
// so it can only stand for a channel that the program receives from one time: the
// call is in the receive itself. Nothing else can name the channel then.
//
// In a select with a default case, a channel that is always ready would hide the
// default, which Go takes as long as the time is not over. So that is an error.

// timerChan is the channel of each wait.
const timerChan = "(.lit 0)"

// isTimeAfter says that e is a call of time.After.
func (t *translator) isTimeAfter(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	return ok && len(c.Args) == 1 && isPkgFunc(t.info, c, "time", "After")
}

// afterRecv translates the channel of <-time.After(d), for a receive that does not
// use the value.
func (sf *sysFunc) afterRecv(recv ast.Expr) (string, bool) {
	u, ok := ast.Unparen(recv).(*ast.UnaryExpr)
	if !ok || u.Op != token.ARROW || !sf.t.isTimeAfter(u.X) {
		return "", false
	}
	// The model does not have the duration, but it has what Go does to compute it.
	sf.expr(ast.Unparen(u.X).(*ast.CallExpr).Args[0])
	return timerChan, true
}

// waitStmt translates the statements <-time.After(d) and time.Sleep(d).
func (sf *sysFunc) waitStmt(e ast.Expr, at ast.Node) bool {
	if _, ok := sf.afterRecv(e); !ok {
		c, ok := ast.Unparen(e).(*ast.CallExpr)
		if !ok || len(c.Args) != 1 || !isPkgFunc(sf.t.info, c, "time", "Sleep") {
			return false
		}
		sf.expr(c.Args[0])
	}
	sf.emit(at, fmt.Sprintf(".recv %s %d %d", timerChan, sf.tmp(), sf.tmp()))
	return true
}

// sysWaits says that one of the functions can wait for a time, so that the program
// needs channel 0.
func (t *translator) sysWaits(order []*ast.FuncDecl) bool {
	found := false
	for _, fd := range order {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if c, ok := n.(*ast.CallExpr); ok {
				found = found || isPkgFunc(t.info, c, "time", "After") || isPkgFunc(t.info, c, "time", "Sleep")
			}
			return !found
		})
	}
	return found
}

// hasDefault says that a select has a default case.
func hasDefault(s *ast.SelectStmt) bool {
	return slices.ContainsFunc(s.Body.List, func(c ast.Stmt) bool { return c.(*ast.CommClause).Comm == nil })
}
