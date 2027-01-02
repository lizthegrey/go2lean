// Package heaptuplereject has assignments of two or more values with a target in a //lean:heap
// node that stay errors (issue #1566).
package heaptuplereject

//lean:heap
type Node struct {
	next *Node
	v    int
	xs   []int
	m    map[string]int
}

func mk(v int) *Node { return &Node{v: v} }

// Calls: Go does not say if it reads a pointer before a call.
//
//lean:may_panic
func Calls(a, b *Node) { a.next.next, b.next = mk(1), mk(2) }

// Header: Go writes the second element in the slice that was there before.
//
//lean:may_panic
func Header(a *Node) { a.xs, a.xs[1] = nil, 5 }

// Shared: the two nodes would have one slice.
//
//lean:may_panic
func Shared(a, b *Node) { a.xs, b.v = b.xs, 1 }

// Twice: a new slice in two fields.
//
//lean:may_panic
func Twice(a, b *Node) {
	s := []int{1}
	a.xs, b.xs = s, s
}

// Maps: as Shared, in both ways.
//
//lean:may_panic
func Maps(a, b *Node) { a.m, b.m = b.m, a.m }

type pair struct{ x, y int }

// Other: a target that is not in a node, and not a variable.
//
//lean:may_panic
func Other(a *Node, p *pair) { a.v, p.x = p.x, a.v }

// Post: a loop has one post statement.
//
//lean:may_panic
func Post(a *Node) {
	//lean:decreases 5 - i
	for i := 0; i < 5; i, a.v = i+1, a.v+i {
	}
}

// Key: the key is the value of k before the statement, so the map goes to a variable first,
// and it is then not new for the node. Length: so is a slice with a length that can panic.
//
//lean:may_panic
func Key(n *Node, k string) string {
	k, n.m = "b", map[string]int{k: 1}
	return k
}

//lean:may_panic
func Length(n *Node, k int) { n.v, n.xs = 1, make([]int, k) }

// Literal: a function literal runs later.
//
//lean:may_panic
func Literal(n *Node, f func() int) int {
	f, n.v = func() int { return n.v }, 2
	return f()
}

// Index: Go does not say if it reads m.v before a call.
//
//lean:may_panic
func Index(n, m *Node) { n.xs[m.v], n.v = one(m), one(m) }

//lean:may_panic
func one(m *Node) int {
	m.v++
	return 1
}
