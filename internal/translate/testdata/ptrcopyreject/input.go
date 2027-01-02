// Package ptrcopyreject has copies of pointers in functions that write
// through a pointer, where Go and a model with two copies differ, or where
// go2lean does not follow the copy (issue #1569).
package ptrcopyreject

type Node struct {
	v    int
	next *Node
}

type List struct {
	head, tail *Node
	n          int
}

// Read: the other name is read after the write.
//
//lean:ensures true
func Read(l *List, first bool) int {
	p := l.tail
	if first {
		p = l.head
	}
	l.head.v = 7
	return p.v
}

// Through: a write through the copy, which the caller sees.
//
//lean:ensures true
func Through(l *List, first bool) {
	p := l.tail
	if first {
		p = l.head
	}
	p.v = 7
	l.n++
}

// Walk: a write through a pointer that walks the list.
//
//lean:ensures true
func Walk(l *List) {
	p := l.head
	for range 3 {
		if p == nil {
			break
		}
		p.v = 7
		p = p.next
	}
	l.n++
}

// Store: the caller gets the list back with two names for one node.
//
//lean:ensures true
func Store(l *List) { l.tail = l.head }

// Call: the call that writes reads the other name.
//
//lean:ensures true
func Call(l *List) int {
	p, q := l.head, l.tail
	x := write(l.head, p)
	return x + q.v
}

func write(p, q *Node) int {
	p.v = 7
	return q.v
}

// hide writes a node that it took out of the list.
func hide(l *List) {
	n := &Node{next: l.head}
	l.head = nil
	n.next.v = 7
}

// Hidden has an old name for the node.
//
//lean:ensures true
func Hidden(l *List) int {
	old := l.head
	hide(l)
	return old.v
}

// Literal: the pairs do not follow an assignment in a function literal.
//
//lean:ensures true
func Literal(l *List) func(*List) int {
	return func(k *List) int {
		m := &List{}
		m.n = 1
		var p *Node
		p = k.head
		return p.v + m.n
	}
}

// Trusted: the body has no model.
//
//lean:trusted
//lean:ensures true
func Trusted(l *List) int {
	p := l.tail
	if l.n > 3 {
		p = l.head
	}
	l.n++
	return p.v
}

func two() (*Node, *Node) {
	n := &Node{v: 1}
	return n, n
}

func set(n *Node, f func() int) int {
	n.v = 7
	return f()
}

// Closure: the function value reads the other name in the call.
//
//lean:ensures true
func Closure() int {
	a, b := two()
	return set(a, func() int { return b.v })
}

func (n *Node) add(k int) int {
	n.v++
	return n.v + k
}

// Beside: the other name is in the statement, and not in the call.
//
//lean:ensures true
func Beside() int {
	a, b := two()
	x := a.add(1) + b.v
	return x
}
