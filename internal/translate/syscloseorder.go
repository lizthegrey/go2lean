package translate

import (
	"go/ast"
	"slices"
)

// The order of a send and a close of one channel (issue #1378).
//
// Go's race detector reports a send and a close of one channel that nothing
// orders. If each order between the steps of the program is one of Go's memory
// model, the search needs no rule for them: the close can then run first in some
// schedule, and the send panics. But the result of a receive from a buffered
// channel, or the default case of a select, can show that the send is over, with
// no order in Go. The close then never comes first, and S.safe would be proved.
//
// So in a program with such a receive or default case, a send and a close of one
// channel in two goroutines must have an order that go2lean knows:
//
//   - a go statement orders them, or they are in one goroutine; or
//   - a WaitGroup: the goroutine of the send calls Done after it, and a Wait
//     always runs before the close.
//
// In Go, a Wait is after each Done that the counter needed to get to 0. That is
// the Done of the goroutine of the send if no other call of Done can take its
// place, so waited counts them: each goroutine that calls Done has an Add of its
// own, in the statements before its go statement, and calls Done one time. Another
// order, such as a signal on a channel or an atomic countdown, is refused.

// succs gives the instructions that can run after the instruction i of the code.
func (c *sysCode) succs(i int) []int {
	switch x := c.code[i]; x.head {
	case ".jmp":
		return []int{x.num(0)}
	case ".jz":
		return []int{i + 1, x.num(1)}
	case ".select":
		var out []int
		for _, s := range x.args[0].args {
			out = append(out, s.num(len(s.args)-1))
		}
		if d := x.args[1]; d.head == "some" {
			out = append(out, d.num(0))
		}
		return out
	case ".ret", ".halt", ".panic":
		return nil
	}
	return []int{i + 1}
}

// reaches says that the code can go from one of the instructions from to the
// instruction to, and not through the instruction without (-1 for none).
func (c *sysCode) reaches(from []int, to, without int) bool {
	seen := map[int]bool{without: true}
	for todo := slices.Clone(from); len(todo) > 0; {
		i := todo[0]
		todo = todo[1:]
		if i == to && i != without {
			return true
		}
		if seen[i] || i >= len(c.code) {
			continue
		}
		seen[i] = true
		todo = append(todo, c.succs(i)...)
	}
	return false
}

// straight says that the code goes from the instruction a to the instruction b
// with no jump, and that no jump goes to a place between the two.
func (c *sysCode) straight(a, b int) bool {
	if a >= b {
		return false
	}
	for i := range c.code {
		next := c.succs(i)
		if a <= i && i < b {
			if !slices.Equal(next, []int{i + 1}) {
				return false
			}
		} else if slices.ContainsFunc(next, func(n int) bool { return a < n && n <= b }) {
			return false
		}
	}
	return true
}

// envOf gives the function that has the last step of the way p.
func (o *sysRecvFlow) envOf(p sysPath) *sysEnv {
	n := len(p) - 1
	for n > 0 && p[n-1].kind == 'L' {
		n--
	}
	for _, e := range o.envs {
		if slices.Equal(e.path, p[:n]) {
			return e
		}
	}
	return nil
}

// inFunction gives the instruction of the function at the way f to it that is
// the use u, or the call that has the use in it.
func (u sysUse) inFunction(f sysPath) int {
	for _, s := range u.path[len(f):] {
		if s.kind != 'L' {
			return s.lo
		}
	}
	return -1
}

// one gives the thing that the handle is, or nil if it can be more than one.
func (h sysHandle) one() *sysThing {
	if h.any || len(h.refs) != 1 || !h.refs[0].sure {
		return nil
	}
	return h.refs[0].thing
}

// can says that the handle can be the thing.
func (h sysHandle) can(th *sysThing) bool {
	return h.any || slices.ContainsFunc(h.refs, func(r sysRef) bool { return r.thing == th })
}

// closeRace says that a send and a close of one channel can be in two goroutines
// with no order that go2lean knows.
func (o *sysRecvFlow) closeRace() bool {
	any := func(*sysThing) bool { return true }
	return slices.ContainsFunc(o.sends, func(s sysUse) bool {
		return slices.ContainsFunc(o.closes, func(c sysUse) bool {
			return o.parallel(s, c, "chan", any) && !o.waited(s, c)
		})
	})
}

// waited says that a WaitGroup orders the send s before the close c.
func (o *sysRecvFlow) waited(s, c sysUse) bool {
	ch := s.h.one()
	if o.all || ch == nil || c.h.one() != ch {
		return false
	}
	return slices.ContainsFunc(o.waits, func(w sysUse) bool {
		wg := w.h.one()
		// One WaitGroup for one channel: the same statements make the two.
		if wg == nil || !slices.Equal(wg.path[:len(wg.path)-1], ch.path[:len(ch.path)-1]) {
			return false
		}
		return o.always(w, c, wg) && o.counted(s, w, wg)
	})
}

// always says that the Wait w runs, and is over, before each close c.
func (o *sysRecvFlow) always(w, c sysUse, wg *sysThing) bool {
	common := commonPath(w.path, c.path)
	if !before(w.path, c.path, wg.path) || w.path[len(common)].kind != 'I' {
		return false
	}
	e := o.envOf(w.path)
	start := []int{0}
	if o.envOf(wg.path) == e {
		start = []int{wg.path[len(wg.path)-1].lo}
	}
	return !e.reaches(start, c.path[len(common)].lo, w.path[len(common)].lo)
}

// counted says that the Wait w of the WaitGroup wg returns only after the
// goroutine of the send s has called Done, and that it does so after s.
func (o *sysRecvFlow) counted(s, w sysUse, wg *sysThing) bool {
	of := func(list []sysUse) []sysUse {
		return slices.DeleteFunc(slices.Clone(list), func(u sysUse) bool { return !u.h.can(wg) })
	}
	adds, dones := of(o.adds), of(o.dones)
	for _, a := range adds {
		if a.h.one() != wg || !a.known || !before(a.path, w.path, wg.path) {
			return false
		}
	}
	// The instructions with a Done of each goroutine, by its go statement.
	var gos []sysPath
	calls := map[int][]int{}
	for _, d := range dones {
		g := d.path.goroutine()
		if d.h.one() != wg || !d.known || d.n != -1 || g == nil || slices.ContainsFunc(d.path[len(g):], func(s sysStep) bool { return s.kind == 'C' }) {
			return false
		}
		k := slices.IndexFunc(gos, func(p sysPath) bool { return slices.Equal(p, g) })
		if k < 0 {
			k = len(gos)
			gos = append(gos, g)
		}
		calls[k] = append(calls[k], d.inFunction(g))
	}
	left := make([]int, len(adds))
	for i, a := range adds {
		left[i] = a.n
	}
	mine := false
	for k, g := range gos {
		var body *sysEnv
		for _, e := range o.envs {
			if slices.Equal(e.path, g) {
				body = e
			}
		}
		for _, d := range calls[k] {
			after := body.succs(d)
			if slices.ContainsFunc(calls[k], func(d2 int) bool { return body.reaches(after, d2, -1) }) {
				return false // more than one Done
			}
			if slices.Equal(s.path.goroutine(), g) {
				mine = true
				if body.reaches(after, s.inFunction(g), -1) {
					return false // a send after the Done
				}
			}
		}
		// The go statement is before the Wait, and it has an Add of its own.
		stmt := slices.Clone(g)
		stmt[len(stmt)-1].kind = 'I'
		if !before(stmt, w.path, wg.path) {
			return false
		}
		own := false
		for i, a := range adds {
			n := len(a.path) - 1
			if left[i] > 0 && n == len(g)-1 && slices.Equal(a.path[:n], g[:n]) && o.envOf(a.path).straight(a.path[n].lo, g[n].lo) {
				left[i]--
				own = true
				break
			}
		}
		if !own {
			return false
		}
	}
	return mine
}

const closeOrderFix = "close the channel in the goroutine that sends on it, or after a Wait of a WaitGroup, with wg.Add(1) just before each go statement and one Done at the end of each goroutine"

// sysHiddenClose rejects each select with a default case that can hide the order
// of a send and a close: a case is on a channel that can have a buffer. sysRecvOrder
// has the receives.
func (t *translator) sysHiddenClose(o *sysRecvFlow) {
	var seen []ast.Node
	for _, d := range o.defaults {
		buffered := slices.ContainsFunc(o.things, func(th *sysThing) bool {
			return th.kind == "chan" && th.cap > 0 && (o.all || d.h.can(th))
		})
		if !buffered || slices.Contains(seen, d.at) {
			continue
		}
		seen = append(seen, d.at)
		t.unsupportedFix(d.at, "a select with a default case and a channel with a buffer, in a concurrent program with a send and a close that have no order",
			"a select with a default case and a channel that can have a buffer, in a concurrent program with a send and a close of one channel in two goroutines, with no order that go2lean knows. The default case can show that the send is over, and Go does not order the two then, so there can be a race of the send and the close that go2lean does not see",
			"Use no default case, or "+closeOrderFix+". See "+IssueURL(1378))
	}
}
