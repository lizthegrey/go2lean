// Package heapproof has small functions on //lean:heap nodes that can be one node. The default
// proof of each contract passes, and that of each Bad… function, whose contract is false, fails
// (issue #1566).
package heapproof

//lean:heap
type P struct {
	next, prev *P
	v, h       int
	ok         bool
}

//lean:heap
type Q struct {
	next *Q
	v    int
	xs   []int
	m    map[string]int
}

//lean:requires a != nil && b != nil
//lean:ensures a.v == old(b.v) && b.v == old(a.v)
func Swap(a, b *P) {
	x, y := b.v, a.v
	a.v = x
	b.v = y
}

//lean:requires a != nil && b != nil
//lean:ensures a.v == old(b.v) && b.v == old(a.v)
func SwapQ(a, b *Q) {
	x, y := b.v, a.v
	a.v = x
	b.v = y
}

//lean:requires n != nil
//lean:ensures len(n.xs) == 2
func One(n *Q) { n.xs = []int{1, 2} }

//lean:requires n != nil
//lean:ensures len(n.xs) == 2 && n.v == 0
func Two(n *Q) {
	n.xs = []int{1, 2}
	n.v = 0
}

//lean:requires a != nil && b != nil
//lean:ensures b.v == 2 && (a == b || a.v == 1)
func Both(a, b *P) {
	a.v = 1
	b.v = 2
}

// Unlink does not change e, also if e is the node before or after it: then the writes give its
// fields the values that they have.
//
//lean:requires e != nil && e.prev != nil && e.next != nil
//lean:ensures e.v == old(e.v) && e.next == old(e.next) && e.prev == old(e.prev)
func Unlink(e *P) {
	p, n := e.prev, e.next
	p.next = n
	n.prev = p
}

//lean:requires at != nil && e != nil && at != e && at.next != nil && at.next != e
//lean:ensures at.next == e && e.prev == at && e.next == old(at.next) && e.v == old(e.v)
func InsertAfter(at, e *P) {
	n := at.next
	e.prev = at
	e.next = n
	at.next = e
	n.prev = e
}

//lean:requires x != nil && x.next != nil && x.next != x
//lean:ensures result == old(x.next) && result.prev == x && x.next == old(x.next.prev)
func Rotate(x *P) *P {
	y := x.next
	x.next = y.prev
	y.prev = x
	return y
}

//lean:requires a != nil && b != nil && c != nil
//lean:ensures c.v == 3 && (b == c || b.v == 2) && (a == b || a == c || a.v == 1)
func Three(a, b, c *P) {
	a.v = 1
	b.v = 2
	c.v = 3
}

//lean:requires a != nil && b != nil
//lean:ensures result == (a == b)
func Same(a, b *P) bool {
	a.ok = false
	b.ok = true
	return a.ok
}

// BadBoth: a and b can be one node, and then a.v is 2.
//
//lean:requires a != nil && b != nil
//lean:ensures a.v == 1
func BadBoth(a, b *P) {
	a.v = 1
	b.v = 2
}

// BadSwap: the second read is after the first write.
//
//lean:requires a != nil && b != nil
//lean:ensures a.v == old(b.v) && b.v == old(a.v)
func BadSwap(a, b *P) {
	a.v = b.v
	b.v = a.v
}

// BadUnlink: in a ring of two nodes, the node after e is the one before it, and its next changes.
//
//lean:requires e != nil && e.prev != nil && e.next != nil
//lean:ensures result.next == old(e.next.next)
func BadUnlink(e *P) *P {
	p, n := e.prev, e.next
	p.next = n
	n.prev = p
	return n
}

// BadRotate: x.next can be x.
//
//lean:requires x != nil && x.next != nil
//lean:ensures x.next == old(x.next.prev)
func BadRotate(x *P) *P {
	y := x.next
	x.next = y.prev
	y.prev = x
	y.next = nil
	return y
}

//lean:requires n != nil
//lean:ensures len(n.xs) == 3
func BadOne(n *Q) { n.xs = []int{1, 2} }

//lean:requires a != nil && b != nil && c != nil && a != b
//lean:ensures a.v == 1 || a.v == 2
func BadThree(a, b, c *P) {
	a.v = 1
	b.v = 2
	c.v = 3
}
