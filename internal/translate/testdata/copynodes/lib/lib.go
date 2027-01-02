// Package lib has the nodes that q and p use (issue #1850).
package lib

//lean:heap
type Node struct {
	V    int
	next *Node
}

//lean:heap
type List struct {
	root Node
	len  int
}

var Count int

//lean:may_panic
func (l *List) Push(v int) *Node {
	n := &Node{V: v, next: l.root.next}
	l.root.next = n
	l.len++
	return n
}

//lean:may_panic
func (l *List) Len() int { return l.len }

//lean:may_panic
func New() *List { return new(List) }

//lean:may_panic
func Bump() int { Count++; return Count }
