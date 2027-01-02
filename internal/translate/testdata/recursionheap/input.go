// Package recursionheap has recursive functions on //lean:heap nodes and on package
// variables that change (issue #1566).
package recursionheap

//lean:heap
type Node struct {
	Val, Height int
	L, R        *Node
	Kids        []*Node
}

//lean:heap
type item[T any] struct {
	v    T
	next *item[T]
}

// Find is a method with two results, and a measure that reads the heap at the call.
//
//lean:decreases p.Height
func (p *Node) Find(v int) (*Node, bool) {
	if p == nil {
		return nil, false
	}
	if p.Val == v {
		return p, true
	}
	if v < p.Val {
		return p.L.Find(v)
	}
	return p.R.Find(v)
}

// Walk calls itself in a loop. Its parameters have names that the model and the proof use.
//
//lean:requires h >= 0
//lean:decreases h
func Walk(p *Node, h int, rec_h []int, rec_lt, h0, bound int) int {
	if p == nil || h == 0 {
		return len(rec_h)
	}
	n := 0
	for _, k := range p.Kids {
		n += Walk(k, h-1, nil, rec_lt, h0, bound) % 100
		if n > rec_lt {
			break
		}
	}
	p.Val = n
	return n
}

// Len follows a list, and the measure is its length.
//
//lean:decreases length(p)
func Len[T any](p *item[T], n int) int {
	if p == nil {
		return n
	}
	return Len(p.next, n+1)
}

func LenInt(p *item[int]) int { return Len(p, 0) }

var calls int

// Even and Odd call each other and write a package variable. The contract reads it.
//
//lean:requires 0 <= n && 0 <= calls && calls < 1000 && n < 1000
//lean:ensures calls == old(calls) + n + 1
//lean:decreases n
func Even(n int) bool {
	calls++
	if n == 0 {
		return true
	}
	return Odd(n - 1)
}

//lean:requires 0 <= n && 0 <= calls && calls < 2000 && n < 1000
//lean:ensures calls == old(calls) + n + 1
//lean:decreases n
func Odd(n int) bool {
	calls++
	if n == 0 {
		return false
	}
	return Even(n - 1)
}

// Use calls a recursive function from outside of its cycle.
func Use(p *Node) bool {
	_, ok := p.Find(3)
	return ok && Even(4)
}
