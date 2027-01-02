package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"slices"
	"strings"
)

// The timers of time.AfterFunc in a concurrent program (issue #710, step 3 of
// #1125).
//
// As in systimer.go, the model has no real time: a timer that is set can fire in
// each state.
//
// A timer is a channel of the model with room for one value. The timer is set if
// the value is there. A *time.Timer is the number of its channel plus 1, and 0 is
// nil, so == is exact. These functions of the model work on it:
//
//   - a goroutine for each timer, which waits for the value, takes it, starts the
//     function of the program in a new goroutine, and waits again (timerWaiter);
//   - Stop, which takes the value if it is there, in one step (timerStop);
//   - Reset, which puts the value there if it is not, in one step (timerReset).
//     If it is there, the timer stays set, and can fire at each time as before.
//
// So a function that has started goes on after a Stop, and after a Reset it can
// run two times at once, as in Go. The goroutine of a timer that is not set waits
// for ever, and is no part of a deadlock: a state is one only if no goroutine can
// go on and main has not ended.
//
// The results of Stop and Reset are errors. In Go they give no order: the race
// detector knows one from AfterFunc and Reset to the start of the function, and
// none from the timer back to the caller of Stop or Reset (runtime/time.go). But a
// result can show that another goroutine has called Reset. So in
//
//	go func() { x = 1; t.Reset(d) }()
//	if t.Stop() { use(x) }
//
// with a timer that is not set, the two uses of x are a data race, and the model
// would always have the write first. Without the results, the code after a Stop or
// a Reset is the same in each case, so they show nothing.
//
// A timer that time.AfterFunc did not make is an error, and so are its C, a copy of
// it and time.NewTimer.

// isTimer says that the type is time.Timer.
func isTimer(ty types.Type) bool {
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "time" && n.Obj().Name() == "Timer"
}

// sysTimer says that the type is *time.Timer.
func sysTimer(ty types.Type) bool {
	p, ok := types.Unalias(ty).(*types.Pointer)
	return ok && isTimer(p.Elem())
}

// afterFunc gives the function literal of a call of time.AfterFunc, or nil. The
// bool says that it is such a call.
func (t *translator) afterFunc(e ast.Node) (*ast.FuncLit, bool) {
	c, ok := e.(*ast.CallExpr)
	if !ok || len(c.Args) != 2 || !isPkgFunc(t.info, c, "time", "AfterFunc") {
		return nil, false
	}
	lit, _ := ast.Unparen(c.Args[1]).(*ast.FuncLit)
	return lit, true
}

// sysTimers are the functions of the model for the timers of a program. Their
// numbers come after those of the functions of the program.
type sysTimers struct {
	waiters     map[*ast.FuncLit]int
	lits        []*ast.FuncLit
	stop, reset int
}

// findTimers gives a number to each function for the timers of a program.
func (t *translator) findTimers(order []*ast.FuncDecl) {
	t.sysTimers = sysTimers{waiters: map[*ast.FuncLit]int{}}
	uses := false
	for _, fd := range order {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if e, ok := n.(ast.Expr); ok {
				uses = uses || t.info.TypeOf(e) != nil && sysTimer(t.info.TypeOf(e))
			}
			if lit, _ := t.afterFunc(n); lit != nil && !slices.Contains(t.sysTimers.lits, lit) {
				t.sysTimers.lits = append(t.sysTimers.lits, lit)
			}
			return true
		})
	}
	if !uses {
		return
	}
	n := len(order)
	t.sysTimers.stop, t.sysTimers.reset = n, n+1
	for i, lit := range t.sysTimers.lits {
		t.sysTimers.waiters[lit] = n + 2 + i
	}
}

// timerFuncs gives these functions.
func (t *translator) timerFuncs(entry *ast.FuncDecl, index map[*ast.FuncDecl]int) []*sysFunc {
	if t.sysTimers.stop == 0 {
		return nil
	}
	method := func(name, op string) *sysFunc {
		sf := &sysFunc{fd: &ast.FuncDecl{Name: &ast.Ident{NamePos: entry.Pos(), Name: name}, Type: &ast.FuncType{Params: &ast.FieldList{}}}, t: t, ofModel: true, nlocals: 3}
		at := sf.fd.Name
		sf.emit(at, ".jz (.var 0) 3") // nil
		sf.emit(at, fmt.Sprintf(".select [%s 2] (some 2)", op))
		sf.emit(at, ".ret []")
		sf.emit(at, ".panic")
		return sf
	}
	const ch = "(.sub (.var 0) (.lit 1))"
	out := []*sysFunc{
		method("(*time.Timer).Stop", ".recv "+ch+" 1 2"),
		method("(*time.Timer).Reset", ".send "+ch+" (.lit 0)"),
	}
	for _, lit := range t.sysTimers.lits {
		fd := t.sysLit(lit)
		sf := &sysFunc{fd: &ast.FuncDecl{Name: &ast.Ident{NamePos: lit.Pos(), Name: "the timer of time.AfterFunc"}, Type: fd.Type}, t: t, ofModel: true}
		var args []string
		for _, obj := range t.sysCaptures(lit) {
			for range sf.widthOf(obj) {
				args = append(args, fmt.Sprintf("(.var %d)", sf.tmp()))
			}
		}
		timer := sf.tmp()
		sf.emit(lit, fmt.Sprintf(".recv (.var %d) %d %d", timer, sf.tmp(), sf.tmp()))
		sf.emit(lit, fmt.Sprintf(".spawn %d [%s]", index[fd], strings.Join(args, ", ")))
		sf.emit(lit, ".jmp 0")
		out = append(out, sf)
	}
	return out
}

// timerCall translates time.AfterFunc, and a call statement of Stop or Reset of a
// *time.Timer.
func (sf *sysFunc) timerCall(c *ast.CallExpr, stmt bool) (string, bool) {
	t := sf.t
	if lit, ok := t.afterFunc(c); ok {
		if lit == nil {
			sf.errorf(c.Args[1], "a function of time.AfterFunc that is not a function literal (write func() { f() })")
			sf.insideExpr(c.Args[0])
			return "(.lit 0)", true
		}
		// The model does not have the duration, but it has what Go does to
		// compute it.
		sf.expr(c.Args[0])
		args := sf.captureArgs(lit, c)
		ch := sf.tmp()
		sf.emit(c, fmt.Sprintf(".makeChan %d 1", ch))
		sf.emit(c, fmt.Sprintf(".send (.var %d) (.lit 0)", ch))
		sf.emit(c, fmt.Sprintf(".spawn %d [%s]", t.sysTimers.waiters[lit], strings.Join(append(args, fmt.Sprintf("(.var %d)", ch)), ", ")))
		return fmt.Sprintf("(.add (.var %d) (.lit 1))", ch), true
	}
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || !sysTimer(t.info.TypeOf(sel.X)) {
		return "", false
	}
	fid, name := t.sysTimers.stop, sel.Sel.Name
	switch name {
	case "Stop":
	case "Reset":
		fid = t.sysTimers.reset
	default:
		return "", false
	}
	if !stmt {
		sf.errorf(c, "the result of (*time.Timer)."+name+" (it can show what another goroutine did, and Go gives no order for that, so there can be a data race that go2lean does not see: call it as a statement)")
		return "(.lit 0)", true
	}
	timer := sf.expr(sel.X)
	for _, a := range c.Args {
		sf.expr(a)
	}
	sf.emit(c, fmt.Sprintf(".call %d [%s] []", fid, timer))
	return "", true
}
