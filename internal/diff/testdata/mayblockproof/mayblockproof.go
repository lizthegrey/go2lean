// Package mayblockproof has contracts with //lean:may_block (issue #1140):
// the proof of each function whose name starts with Bad must fail.
package mayblockproof

import "time"

//lean:may_block
//lean:ensures result == 0
func Down(n int) int {
	for n != 0 {
		n -= 2
	}
	return n
}

// The function never returns, so this is true.
//
//lean:may_block
//lean:ensures false
func Forever(n int) {
	for {
		n++
	}
}

//lean:may_block
//lean:ensures result == 1
func Caller(n int) int { return Down(n) + 1 }

// Down can return.
//
//lean:may_block
//lean:ensures false
func BadFalse(n int) int {
	for n != 0 {
		n -= 2
	}
	return n
}

// The loop can end at the first turn: the proof does not know the bound, so
// it cannot say that a long loop does not return.
//
//lean:may_block
//lean:ensures false
func BadLong(n int) int {
	i := 0
	for i != 1000000 {
		i++
	}
	return i
}

//lean:may_block
//lean:ensures result == 2
func BadResult(n int) int {
	for n != 0 {
		n -= 2
	}
	return n
}

//lean:may_block
//lean:ensures false
func BadCaller(n int) int { return Down(n) }

// It can panic, and the contract does not permit that.
//
//lean:may_block
func BadPanic(xs []int, i int) int {
	for xs[i] != 0 {
		i++
	}
	return i
}

// The panic is after the loop.
//
//lean:may_block
func BadLate(xs []int, n int) int {
	return xs[Down(n)]
}

// The invariant is false after the first turn.
//
//lean:may_block
//lean:ensures result == 5
func BadInvariant(n int) int {
	i := 5
	//lean:invariant i == 5
	for n != 0 {
		i++
		n -= 2
	}
	return i
}

// Node is a list, which can be a ring.
//
//lean:heap
type Node struct {
	N    int
	Next *Node
}

//lean:may_block
//lean:requires p != nil
//lean:ensures result != nil
func Last(p *Node) *Node {
	//lean:invariant p != nil
	for p.Next != nil {
		p = p.Next
	}
	return p
}

//lean:may_block
//lean:requires p != nil
func LastN(p *Node) int { return Last(p).N }

//lean:may_block
//lean:requires p != nil
//lean:ensures false
func BadLastN(p *Node) int { return Last(p).N }

//lean:may_block
//lean:ensures result == 0
func Poll(n int) int {
	start := time.Now()
	for time.Since(start) < 1000 {
	}
	return Down(n)
}

//lean:may_block
//lean:ensures result == 0
func PollCaller(n int) int { return Poll(n) }

//lean:may_block
//lean:ensures false
func BadPoll(n int) int { return Poll(n) }

var count int

//lean:may_block
//lean:ensures result == n
func Spin(n int) int {
	for count != n {
		count += 2
	}
	return count
}

//lean:may_block
//lean:ensures result == 3
func SpinCaller() int { return Spin(3) }
