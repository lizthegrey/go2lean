// Package kidscopy copies elements of the slices of a tree, with no node that reaches itself. See
// kidslicereject.
package kidscopy

type Node struct {
	kids []*Node
	k    int
}

// Copies moves elements with copy, with no node that reaches itself.
//
//lean:may_panic
func Copies(a int8) (int, int) {
	n := &Node{kids: []*Node{&Node{k: int(a)}, &Node{k: 2, kids: []*Node{&Node{k: 7}}}, &Node{k: 3}}}
	copy(n.kids, n.kids[1:])
	m := &Node{kids: []*Node{&Node{k: 1, kids: []*Node{&Node{k: int(a)}}}, &Node{k: 5}}}
	copy(m.kids, m.kids[0].kids)
	return n.kids[0].k + n.kids[1].k, m.kids[0].k + m.kids[1].k
}

// Siblings copies a part of the value to another part, which is not above it.
//
//lean:may_panic
func Siblings(a int8) int {
	n := &Node{kids: []*Node{&Node{k: 1, kids: []*Node{nil}}, &Node{k: int(a)}}}
	copy(n.kids[0].kids, []*Node{n.kids[1]})
	return n.kids[0].kids[0].k
}
