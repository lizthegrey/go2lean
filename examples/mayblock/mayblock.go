// Package mayblock has functions that need not return (go2lean issue #1140).
// With //lean:may_block a loop needs no //lean:decreases, and the contract
// says: if the function returns, then the ensures lines are true. The proof
// still shows that the function does not panic. Each caller has the directive
// too.
package mayblock

import "sync/atomic"

// Collatz stops at 1. No one knows if it does so for each n, so there is no
// //lean:decreases for the loop.
//
//lean:may_block
//lean:ensures result == 1
func Collatz(n int) int {
	for n != 1 {
		if n%2 == 0 {
			n = n / 2
		} else {
			n = 3*n + 1
		}
	}
	return n
}

// Probe looks at each step-th element, from the start again after the end,
// until it finds want. It does not return if it never gets to one. The index
// is always in range: a function that can block still must not panic.
//
//lean:may_block
//lean:requires 0 < len(xs) && len(xs) <= 1000 && 0 <= step && step <= 1000
//lean:ensures 0 <= result && result < len(xs) && xs[result] == want
func Probe(xs []int, step, want int) int {
	i := 0
	//lean:invariant 0 <= i && i < len(xs)
	for {
		if xs[i] == want {
			return i
		}
		i = (i + step) % len(xs)
	}
}

// First gives the element after the one that Probe finds, or want if it is
// the last one. It calls a function that can block, so it can block too.
//
//lean:may_block
//lean:requires 0 < len(xs) && len(xs) <= 1000
//lean:ensures len(xs) == 1 ==> result == want
func First(xs []int, want int) int {
	i := Probe(xs, 1, want)
	if i+1 < len(xs) {
		return xs[i+1]
	}
	return want
}

// Gate is open when another goroutine has stored a value that is not 0.
type Gate struct {
	v atomic.Int64
}

// Wait waits for the gate and gives its value.
//
//lean:may_block
//lean:requires g != nil
//lean:ensures result != 0
func (g *Gate) Wait() int64 {
	v := g.v.Load()
	//lean:invariant g != nil
	for v == 0 {
		v = g.v.Load()
	}
	return v
}
