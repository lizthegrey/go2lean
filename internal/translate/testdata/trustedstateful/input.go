// Package trustedstateful has //lean:trusted functions that give the translated code functions
// with no state (issue #1077).
package trustedstateful

import (
	"regexp"
	"slices"
	"sort"
)

type counter struct{ n int }

func (c *counter) inc() int { c.n++; return c.n }

func (c *counter) get() int { return c.n }

func (c counter) val() int { return c.n }

func one() int { return 1 }

//lean:trusted
func number(p int) func() int {
	n := 0
	for i := range p {
		n += i
	}
	return func() int { return n + p }
}

//lean:trusted
func own() func() int {
	return func() int {
		n, s := 0, []int{1}
		n++
		s[0]++
		return n + s[0]
	}
}

//lean:trusted
func memory() func(int) int {
	s, m := []int{1, 2}, map[int]int{1: 2}
	return func(i int) int {
		n := m[i]
		for _, x := range s {
			n += x
		}
		return n + slices.Max(s)
	}
}

//lean:trusted
func method() func() int { return (&counter{1}).get }

//lean:trusted
func literal() func() int {
	c := &counter{1}
	return func() int { return c.get() }
}

//lean:trusted
func value() func() int { return counter{1}.val }

//lean:trusted
func named() func() int { return one }

//lean:trusted
func match() func(string) bool { return regexp.MustCompile("a").MatchString }

//lean:trusted
func matches() func(string) bool {
	re := regexp.MustCompile("a")
	return func(s string) bool { return re.MatchString(s) }
}

//lean:trusted
func same[T any](f func() T) func() T { return func() T { return f() } }

//lean:trusted
func later(f func() int) func() func() int { return func() func() int { return f } }

//lean:trusted
func values(s []int) func(func(int) bool) { return slices.Values(slices.Clone(s)) }

// inside has a function with a state, and gives only a number.
//
//lean:trusted
func inside(f func() int) int {
	c := &counter{}
	g := c.inc
	return g() + g() + f()
}

// sum has a loop that never stops the iterator.
//
//lean:trusted
func sum(g func(func(int) bool)) (n int) {
	for x := range g {
		if x < 0 {
			continue
		}
		for range 3 {
			break
		}
		n += x
	}
	return n
}

// add gives g a function that writes the variables of add, and does not look at them.
//
//lean:trusted
func add(g func(func(int) bool)) (n, count int, all []int, last int) {
	g(func(x int) bool {
		n += x
		count++
		all = append(all, x)
		last = x
		return true
	})
	return n, count, all, last
}

// keep collects in a new slice, and reads it after the call.
//
//lean:trusted
func keep(g func(func(int))) int {
	all := make([]int, 0, 4)
	all = append(all, 1)
	g(func(x int) { all = append(all, x) })
	n := all[0]
	for _, x := range all {
		n += x
	}
	return n + len(all)
}

type each struct{ f func(func(int)) }

// collect gives the literal to a function in the receiver.
//
//lean:trusted
func (e each) collect() (all []int) {
	e.f(func(x int) { all = append(all, x) })
	return all
}

// fresh gives a function with a new variable for each call.
//
//lean:trusted
func fresh(g func(func(int))) func() int {
	return func() int {
		n := 0
		g(func(x int) { n += x })
		return n
	}
}

//lean:trusted
func order(s []int, less func(int, int) bool) {
	sort.Slice(s, func(i, j int) bool { return less(s[i], s[j]) })
}

// Twice calls one of them two times.
//
//lean:may_panic
//lean:ensures result
func Twice() bool {
	f := number(3)
	a := f()
	b := f()
	return a == b
}

// Uses calls the others.
//
//lean:may_panic
func Uses() int {
	s := []int{2, 1}
	order(s, func(a, b int) bool { return a < b })
	n := own()() + memory()(1) + method()() + literal()() + value()() + named()() + same(one)() + later(one)()() + inside(one)
	if match()("a") && matches()("a") {
		n++
	}
	_ = values(s)
	n += keep(func(add func(int)) { add(1) })
	n += len(each{func(add func(int)) { add(1) }}.collect())
	n += fresh(func(add func(int)) { add(1) })()
	_, _, _, _ = add(func(yield func(int) bool) { _ = yield(1) })
	return n + sum(func(yield func(int) bool) { _ = yield(1) })
}
