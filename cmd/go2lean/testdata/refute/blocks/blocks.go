// Package blocks has functions with //lean:may_block (issue #1140).
package blocks

import "time"

// Down does not return for an odd n. Its contract is false for n = 4.
//
//lean:may_block
//lean:ensures result == n
func Down(n int) int {
	k := n
	for k != 0 {
		k -= 2
	}
	return k
}

// At can panic, which the contract does not permit.
//
//lean:may_block
func At(xs []int, i int) int {
	for xs[i] != 0 {
		i++
	}
	return i
}

// Both permits a panic too.
//
//lean:may_block
//lean:may_panic
//lean:ensures result == 7
func Both(xs []int, i int) int {
	for xs[i] != 0 {
		i++
	}
	return i
}

// Node is a list.
//
//lean:heap
type Node struct {
	N    int
	Next *Node
}

// Last does not return for a ring, or an odd n.
//
//lean:may_block
//lean:requires p != nil
//lean:ensures result == 3
func Last(p *Node, n int) int {
	//lean:invariant p != nil
	for p.Next != nil {
		p = p.Next
	}
	//lean:invariant p != nil
	for n != 0 {
		n -= 2
	}
	return p.N
}

// Make uses the heap, and has no pointer.
//
//lean:may_block
//lean:ensures result == 3
func Make(n int) int {
	p := &Node{}
	//lean:invariant p != nil
	for n != 0 {
		n -= 2
		p.N++
	}
	return p.N
}

// Clock reads an input if n is not negative.
//
//lean:may_block
//lean:ensures result == 0
func Clock(n int) int64 {
	if n < 0 {
		return -1
	}
	t := time.Now()
	for n != 0 {
		n -= 2
	}
	return t.Unix()
}
