// Package heaptuple has assignments of two or more values where a target is in a //lean:heap
// node. Go reads all the pointers, indexes and values first, and then writes the targets from
// left to right (issue #1566).
package heaptuple

//lean:heap
type Node struct {
	prev, next *Node
	v          int
	xs         []int
	a          [3]int
	m          map[string]int
}

// Unlink reads the two pointers and the two values before the writes.
//
//lean:requires e != nil && e.prev != nil && e.next != nil
func Unlink(e *Node) { e.prev.next, e.next.prev = e.next, e.prev }

// Swap has the value of each in the other.
//
//lean:requires a != nil && b != nil
//lean:ensures a.v == old(b.v) && b.v == old(a.v)
func Swap(a, b *Node) { a.v, b.v = b.v, a.v }

// Reverse writes a variable whose node the statement writes too.
//
//lean:may_panic
func Reverse(l *Node) *Node {
	var prev *Node
	cur := l
	//lean:decreases length(cur)
	for cur != nil {
		prev, cur.next, cur = cur, prev, cur.next
	}
	return prev
}

// Rotate has a name that no target writes, which needs no new variable.
//
//lean:may_panic
func Rotate(x *Node) *Node {
	y := x.next
	x.next, y.prev = y.prev, x
	return y
}

// Elements has elements of a slice, an array and a map, and an index that is not an int.
//
//lean:may_panic
func Elements(n *Node, i, j int, k uint8) {
	n.xs[i], n.xs[j] = n.xs[j], n.xs[i]
	n.a[k], k, n.v = n.v, 2, n.a[k]
	n.m["a"], n.m["b"] = n.m["b"], 3
	n.a[k] = 4
}

// New has values that read nothing, and nil.
//
//lean:requires n != nil
//lean:ensures len(n.xs) == 2 && n.next == nil && n.v == 0
func New(n *Node) {
	n.xs, n.m, n.next, n.v = []int{1, 2}, make(map[string]int), nil, 0
}

// Before has values that read what an earlier target writes.
//
//lean:may_panic
func Before(n *Node) {
	n.v, n.next = 5, &Node{v: n.v}
	n.xs, n.v = nil, len(n.xs)
	n.a[1], n.xs = n.v, nil // an array is in the node
}
