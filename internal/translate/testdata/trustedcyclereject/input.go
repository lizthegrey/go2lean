package trustedcyclereject

import "time"

// The function literals of a trusted body call each other, or a loop swaps the
// variables that have them. When one of them runs depends on when the others do
// (issues #1430 and #1735).

type Q struct{ N int }

// The goroutine runs a, which calls b, which writes q.
//
//lean:trusted
//lean:requires q != nil
//lean:ensures true
func Start(q *Q) {
	var a, b func()
	a = func() {
		if q.N > 9 {
			b()
		}
	}
	b = func() {
		q.N = 7
		if q.N > 9 {
			a()
		}
	}
	go a()
}

// The same with three literals, and the library calls the first one.
//
//lean:trusted
//lean:requires q != nil
//lean:ensures true
func Timer(q *Q) {
	var a, b, c func()
	a = func() {
		if q.N > 9 {
			b()
		}
	}
	b = func() {
		if q.N > 8 {
			c()
		}
	}
	c = func() {
		q.N = 7
		if q.N > 9 {
			a()
		}
	}
	time.AfterFunc(1, a)
}

// The literal comes back in a slice, through two variables.
//
//lean:trusted
//lean:ensures true
func Keep(p []func([]byte)) {
	var a, b func([]byte)
	for range 2 {
		a, b = b, a
		a = func(x []byte) { x[0] = 7 }
	}
	p[0] = b
}

// Each function of the chain gives its function to the next one in a literal,
// and the last one keeps it. So the first one does not only call it.

func step1(f func()) { g := func() { f() }; step2(g) }

func step2(f func()) { g := func() { f() }; step3(g) }

func step3(f func()) { g := func() { f() }; step4(g) }

func step4(f func()) { g := func() { f() }; step5(g) }

func step5(f func()) { go f() }

//lean:trusted
//lean:requires q != nil
//lean:ensures true
func Chain(q *Q) {
	step1(func() { q.N = 7 })
}
