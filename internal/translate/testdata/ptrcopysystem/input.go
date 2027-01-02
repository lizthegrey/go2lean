// Package ptrcopysystem has a copy of a pointer in a function that writes
// through a pointer, in a package with a concurrent program. Another goroutine
// can write the memory, so the pairs of names do not decide it (issue #1569).
package ptrcopysystem

type Node struct{ v int }

type List struct {
	head, tail *Node
	n          int
}

// Last is accepted in a package with no //lean:system function.
//
//lean:ensures true
func Last(l *List) int {
	p := l.tail
	if l.n > 3 {
		p = l.head
	}
	l.n++
	if p == nil {
		return 0
	}
	return p.v
}

// Set is accepted there too (issue #1620).
//
//lean:ensures true
func Set(l *List, n *Node) { l.head = n }

type Holder struct{ v any }

// Hold stores an interface value.
//
//lean:ensures true
func Hold(h *Holder, v any) { h.v = v }

//lean:system
func Main() {
	c := make(chan int)
	go func() { c <- 1 }()
	<-c
}
