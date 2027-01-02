// Package panicorder has expressions with an operand that can panic and a call that ends the
// program, where the model has the order of Go (issue #1855).
package panicorder

import "os"

type P struct {
	n int
	s []int
}

type I interface{ M(n int) int }

type T struct{}

func (T) M(n int) int { return n }

func (p *P) Get(n int) int { return n }

func add(a, b int) int { return a + b }

func inc(n int) int { return n + 1 }

func stop() int {
	os.Exit(8)
	return 1
}

func Index(s []int) int { return s[stop()] }

func Store(s []int) { s[0] = stop() }

func Field() {
	var p *P
	p.n = stop()
}

func Element() {
	var p *P
	p.s[1] = stop()
}

func Key(s []int) {
	m := map[int]int{}
	m[s[0]] = stop()
}

func Receiver() int {
	var p *P
	return p.Get(stop())
}

func Interface() int {
	var i I
	return i.M(stop())
}

func First(s []int) int { return add(inc(s[0]), stop()) }

func And(s []int) bool { return s[0] == 1 && stop() == 2 }

func Two(s []int) (x int) {
	s[0], x = 1, stop()
	return x
}
