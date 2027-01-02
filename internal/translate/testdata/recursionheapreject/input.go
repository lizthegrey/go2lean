// Package recursionheapreject has recursive functions on //lean:heap nodes that the model
// does not have (issue #1566).
package recursionheapreject

//lean:heap
type Node struct {
	Val  int
	L, R *Node
}

// NoMeasure needs a measure.
//
//lean:ensures true
func NoMeasure(p *Node) int {
	if p == nil {
		return 0
	}
	return NoMeasure(p.L)
}

// TwoFields follows two fields, so the length of the list is not known.
//
//lean:decreases length(p)
func TwoFields(p *Node) int {
	if p == nil {
		return 0
	}
	return TwoFields(p.L) + TwoFields(p.R)
}

//lean:heap
type A struct {
	v    int
	next *B
}

//lean:heap
type B struct {
	v    int
	next *A
}

// TwoTypes follows a list with nodes of two types, which are in two stores.
//
//lean:decreases length(p)
func TwoTypes(p *A, q *B) int {
	if p == nil || q == nil {
		return 0
	}
	return TwoTypes(q.next, p.next)
}

// Value uses itself as a function value.
//
//lean:decreases n
func Value(p *Node, n int) int {
	f := Value
	return f(p.L, n-1)
}

//lean:decreases n
func Defer(p *Node, n int) {
	p.Val++
	defer Defer(p.L, n-1)
}

//lean:may_panic
//lean:decreases n
func Panics(p *Node, n int) int {
	if n <= 0 {
		return p.Val
	}
	return Panics(p.L, n-1)
}

//lean:heap
type item[T any] struct {
	v    T
	next *item[T]
}

//lean:decreases n
func Other[T, U any](p *item[T], q *item[U], n int) int {
	if n <= 0 || p == nil {
		return 0
	}
	return Other(q, p, n-1)
}

type tree interface{ Sum(n int) int }

//lean:decreases n
func (p *Node) Sum(n int) int { return sumOf(p, n-1) + p.Val }

//lean:decreases n
func sumOf(t tree, n int) int { return t.Sum(n) }
