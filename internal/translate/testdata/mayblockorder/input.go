// Package mayblockorder has statements with a call that can block and another
// operation that can panic. Go does not say which one is first (issue #1140):
// xs[i:][0] = wait() panics for a wrong i, and the model waits for the call.
package mayblockorder

type k struct{ a int }

type node struct {
	n  int
	xs []int
	a  [2]int
}

func (n node) get(i int) int { return i }

func (n *node) add(i int) int { return i }

type outer struct{ *node }

type runner interface{ run(int) int }

func (k) run(int) int { return 1 }

//lean:may_block
func wait() int {
	for {
	}
}

func add(a, b int) int { return a + b }

//lean:may_block
//lean:ensures true
func Bad0(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	xs[i:][0] = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad1(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	xs[i] = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad2(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	xs[len(ss[i])] = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad3(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	xs[min(ys[i], 0)] = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad4(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	m[k{a: 1 / z}] = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad5(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	xs[len([]byte(ss[i]))] = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad6(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	n[s[i:]] = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad7(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	xs[i:][0] += wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad8(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	xs[i:][0], a = wait(), 1
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad9(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	t.xs[i:][0] = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad10(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	ts[i:][0].n = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad11(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	xs[ys[i:][0]] = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad12(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = xs[i:][wait()]
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad13(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = wait() + xs[i]
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad14(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = wait() + 1%z
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad15(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = wait() + 1<<i
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad16(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a, a = wait(), wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad17(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = add(xs[i], wait())
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad18(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = add(add(1, 2), wait())
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad19(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = wait() + f(1)
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad20(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = f(wait())
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad21(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = p.n + wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad22(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	p.n = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad23(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	*q = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad24(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = p.a[wait()]
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad25(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = pa[wait()]
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad26(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = p.get(wait())
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad27(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = wait() + v.(int)
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad28(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	n["a"] = wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad29(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	n["a"], a = 1, wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad30(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	xs[i], a = 1, wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad31(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a, b = wait(), v == w
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad33(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = wait() + len(make([]int, i))
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad34(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = wait() + [2]int(xs)[0]
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad35(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	xs[i] /= wait()
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad36(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = wait() + g.run(1)
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func Bad37(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = wait() + a2[i]
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func BadInterface(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = g.run(wait())
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func BadEmbedded(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	a = o.add(wait())
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func BadGo(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	go add(xs[i], wait())
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func BadExpr(
	xs []int, ys []int, ss []string, ts []node, m map[k]int, n map[string]int,
	t node, o outer, p *node, q *int, pa *[2]int, a2 [2]int, f func(int) int, g runner, v, w any, s string, i, z int,
) {
	a, b := 0, false
	add(xs[i], wait())
	_, _ = a, b
}

//lean:may_block
//lean:ensures true
func BadIf(xs []int, i int) int {
	if wait() == xs[i] {
		return 1
	}
	return 0
}

//lean:may_block
//lean:ensures true
func BadFor(xs []int, i int) {
	//lean:decreases 0
	for i := 0; wait() == xs[i]; i++ {
	}
}

//lean:may_block
//lean:ensures true
func BadReturn(xs []int, i int) (int, int) {
	return xs[i], wait()
}

//lean:may_block
//lean:ensures true
func BadVar(xs []int, i int) int {
	var a, b = xs[i], wait()
	return a + b
}

//lean:may_block
//lean:ensures true
func BadSwitch(xs []int, i int) int {
	switch xs[i] {
	case 1, wait():
		return 1
	}
	return 0
}

//lean:may_block
//lean:ensures true
func BadRange(xs []int, i int) int {
	for range xs[i:][:wait()] {
	}
	return 0
}

//lean:may_block
//lean:ensures true
func BadDefer(xs []int, i int) {
	defer add(xs[i], wait())
}

//lean:may_block
//lean:ensures true
func BadCase(xs []int, a, i int) int {
	switch a {
	case xs[i], wait():
		return 1
	}
	return 0
}

//lean:may_block
//lean:ensures true
func BadRangeTarget(xs []int, i int) {
	for xs[i] = range wait() {
	}
}

//lean:may_block
//lean:ensures true
func BadSliceArray(p *[3]int) (int, int) {
	xs, n := p[:], wait()
	return len(xs), n
}

type box struct{ v any }

//lean:may_block
//lean:ensures true
func BadCompareStructs(a, b box) (bool, int) {
	x, n := a == b, wait()
	return x, n
}
