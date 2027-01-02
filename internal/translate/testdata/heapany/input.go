// Package heapany has a //lean:heap node with an any (#1566).
package heapany

//lean:heap
type node struct {
	value any
	next  *node
}

type List struct {
	head *node
	size int
}

type Point struct{ X, Y int }

// Box has an any in it: what that one holds follows the same rule.
type Box struct {
	P Point
	V any
}

func (l *List) Push(v any) {
	l.head = &node{value: v, next: l.head}
	l.size++
}

func (l *List) Set(v any) {
	if l.head != nil {
		l.head.value = v
	}
}

func (l *List) First() (any, bool) {
	if l.head == nil {
		return nil, false
	}
	return l.head.value, true
}

func Points(a, b int) int {
	l := &List{}
	l.Push(Point{a, b})
	l.Push(Box{Point{b, a}, a})
	v, _ := l.First()
	switch x := v.(type) {
	case Point:
		return x.X
	case Box:
		return x.P.Y
	case nil:
		return 0
	}
	return -1
}

// E is an error that holds no memory.
type E struct{ n int }

func (e E) Error() string { return "e" }

func (l *List) PushError(n int) { l.Push(E{n}) }
