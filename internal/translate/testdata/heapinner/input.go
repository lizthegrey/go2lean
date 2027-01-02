// Package heapinner has //lean:heap nodes with another node in them (issue #1850): a list
// whose root is the last and the first neighbour of its elements.
package heapinner

//lean:heap
type node[K comparable, V any] struct {
	next, prev *node[K, V]
	list       *List[K, V]
	key        K
	val        V
}

// reset has a pointer receiver, so l.root.reset() is a call with &l.root.
//
//lean:requires n != nil
func (n *node[K, V]) reset() {
	n.next = n
	n.prev = n
}

//lean:heap
type List[K comparable, V any] struct {
	root node[K, V]
	len  int
}

//lean:requires l != nil && &l.root != nil
//lean:ensures l.root.next == &l.root && l.root.prev == &(l.root)
//lean:ensures l.len == 0 && &l.root == old(&l.root)
func (l *List[K, V]) Init() *List[K, V] {
	l.root.next = &l.root
	(*l).root.prev = &(l.root)
	l.len = 0
	return l
}

//lean:may_panic
func New[K comparable, V any]() *List[K, V] { return new(List[K, V]).Init() }

//lean:may_panic
func (l *List[K, V]) PushFront(k K, v V) *node[K, V] {
	if l.root.next == nil {
		l.root.reset()
	}
	e, at := &node[K, V]{key: k, val: v}, &l.root
	e.prev = at
	e.next = at.next
	e.prev.next = e
	e.next.prev = e
	e.list = l
	l.len++
	return e
}

//lean:may_panic
func (l *List[K, V]) Back() *node[K, V] {
	if p := l.root.prev; l.len > 0 && p != &l.root {
		return p
	}
	return nil
}

//lean:may_panic
func (n *node[K, V]) Prev() *node[K, V] {
	if p := n.prev; n.list != nil && p != &n.list.root {
		return p
	}
	return nil
}

// Each list has a root of its own, and a field of a literal keeps its value.
//
//lean:may_panic
func Ring[K comparable, V any](a, b K, v, w V) (V, int, bool) {
	l, m, k := New[K, V](), &List[K, V]{}, &(List[K, V]{len: 7})
	l.PushFront(a, v)
	l.PushFront(b, w)
	m.PushFront(b, v)
	return l.Back().Prev().val, k.len + m.len, &l.root == &m.root
}

// Two nodes in one, of a type with no type parameters.
//
//lean:heap
type span struct{ from, to point }

//lean:heap
type point struct{ x, y int }

//lean:requires s != nil && &s.from != nil && &s.to != nil && &s.from != &s.to
//lean:ensures s.from.x == d && s.to.x == old(s.to.x)
func (s *span) setFrom(d int) {
	p := &s.from
	p.x = d
}

//lean:may_panic
func Span(d int) int {
	s := new(span)
	s.to.x = 1
	s.from.y += d
	s.setFrom(d)
	return s.from.x + s.from.y + s.to.x
}

// A list of another type with a field of the same name.
type pair struct{ root, len int }

func (p pair) sum() int { return p.root + p.len }
