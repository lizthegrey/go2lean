// Package syscontextdone compares the Done channels of two contexts. In Go the
// contexts that are cancelled before a call of Done have the same channel.
package syscontextdone

import "context"

type signal <-chan struct{}

type holder struct {
	n    int
	done signal
}

//lean:system
//lean:always x != y || n == 0
//lean:always h != k || n == 0
func Done() {
	a, stopA := context.WithCancel(context.Background())
	b, stopB := context.WithCancel(context.Background())
	stopA()
	stopB()
	n := 0
	if a.Done() == b.Done() {
		n++
	}
	x, y := a.Done(), b.Done()
	if x != y {
		n++
	}
	h, k := holder{1, a.Done()}, holder{1, b.Done()}
	if h == k {
		n++
	}
	var s signal = a.Done()
	if s == signal(b.Done()) || (holder{1, s}) == (holder{1, y}) || [1]signal{s} == [1]signal{y} {
		n++
	}
}

// A program with no Done channel has one channel for each make.
//
//lean:system
func NoContext() {
	c, d := make(chan struct{}), make(chan struct{})
	var x, y <-chan struct{} = c, d
	if x == y {
		panic("the same")
	}
}
