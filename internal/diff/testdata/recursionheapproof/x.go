// Package recursionheapproof has recursive functions in HeapM: the default proof of the ones
// whose name starts with Bad must fail, and each other one must build (TestRecursionProof).
package recursionheapproof

//lean:heap
type Node struct {
	Val, Height int
	Next        *Node
}

var calls int

//lean:requires n >= 0
//lean:decreases n
func Good(p *Node, n int) int {
	if p == nil || n == 0 {
		return 0
	}
	p.Val++
	return Good(p.Next, n-1)
}

// BadSame passes the same measure, and its postcondition would be true of no call.
//
//lean:requires n >= 0
//lean:ensures result == 1 && result == 2
//lean:decreases n
func BadSame(p *Node, n int) int {
	calls++
	return BadSame(p, n)
}

// BadUp makes the measure of the next node greater before the call.
//
//lean:requires p != nil && p.Height == 5 && p.Next != nil
//lean:ensures result == 1 && result == 2
//lean:decreases p.Height
func BadUp(p *Node) int {
	p.Next = p
	p.Height = 5
	return BadUp(p.Next)
}

// GoodState writes the measure: it is smaller in the heap at the call.
//
//lean:requires 0 <= calls
//lean:ensures result == 1
//lean:decreases calls
func GoodState(p *Node) int {
	if calls == 0 {
		return 1
	}
	calls--
	return GoodState(p)
}

// BadCycle walks a cycle.
//
//lean:requires p != nil && p.Next == p
//lean:ensures result == 1 && result == 2
//lean:decreases length(p)
func BadCycle(p *Node) int {
	return BadCycle(p.Next)
}

// BadPost is false after the last call.
//
//lean:requires n >= 0
//lean:ensures calls == old(calls)
//lean:decreases n
func BadPost(n int) {
	if n > 0 {
		calls = n
		BadPost(n - 1)
	}
}
