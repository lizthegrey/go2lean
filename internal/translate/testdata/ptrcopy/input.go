// Package ptrcopy has copies of pointers in functions that write through a
// pointer (issue #1569). No write reaches memory whose other name is read
// after it, so the copy in the model is the memory in Go.
package ptrcopy

type Tag struct{ id int }

type Node struct {
	v    int
	next *Node
	tag  *Tag
}

type List struct {
	head, tail *Node
	n          int
}

// Count: the write is not of the memory of a node.
func Count(l *List) int {
	last := l.tail
	if l.n > 3 {
		last = l.head
	}
	l.n++
	if last == nil {
		return 0
	}
	return last.v
}

// Walk: a pointer walks the list while the function writes the list itself.
func Walk(l *List) int {
	sum := 0
	p := l.head
	//lean:decreases length(p)
	for p != nil {
		sum += p.v
		l.n++
		p = p.next
	}
	return sum
}

// Choose: the place is not the same on all paths, and nothing reads it after
// the write.
func Choose(l *List, first bool) int {
	p := l.tail
	if first {
		p = l.head
	}
	if p == nil || l.head == nil {
		return 0
	}
	x := p.v
	l.head.v = 7
	return x
}

// New: the pointer in the new node is a local that nothing writes.
func New(l *List, t *Tag) int {
	n := &Node{v: 1, tag: t}
	n.v = 2
	l.n = n.v
	return n.tag.id
}

func two() (*Tag, *Tag) {
	t := &Tag{id: 1}
	return t, t
}

func set(t *Tag, id int) int {
	t.id = 7
	return id
}

func read(t *Tag) int { return t.id }

// Number: the call gets a number of the second name, and not the name.
func Number() int {
	a, b := two()
	return set(a, b.id)
}

func Called() int {
	a, b := two()
	return set(a, read(b))
}
