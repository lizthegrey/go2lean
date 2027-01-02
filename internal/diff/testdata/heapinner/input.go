// Package heapinner has //lean:heap nodes with another node in them (issue #1850):
// TestHeapInner compares the model with Go.
package heapinner

//lean:heap
type node[V any] struct {
	next, prev *node[V]
	list       *list[V]
	val        V
	id         int
}

//lean:heap
type list[V any] struct {
	root node[V]
	len  int
}

func newList[V any]() *list[V] { return new(list[V]).init() }

// zero is a list that is not ready.
func zero[V any]() *list[V] { return &list[V]{} }

func (l *list[V]) init() *list[V] {
	l.root.next, l.root.prev = &l.root, &l.root
	l.len = 0
	return l
}

func (l *list[V]) insert(e, at *node[V]) *node[V] {
	e.prev = at
	e.next = at.next
	e.prev.next = e
	e.next.prev = e
	e.list = l
	l.len++
	return e
}

func (l *list[V]) pushFront(v V) *node[V] {
	if l.root.next == nil {
		l.init()
	}
	return l.insert(&node[V]{val: v}, &l.root)
}

func (l *list[V]) back() *node[V] {
	if p := l.root.prev; l.len > 0 && p != &l.root {
		return p
	}
	return nil
}

func (l *list[V]) remove(e *node[V]) V {
	e.prev.next = e.next
	e.next.prev = e.prev
	e.next = nil
	e.prev = nil
	e.list = nil
	l.len--
	return e.val
}

// sums walks the ring from the root, in both directions.
func sums[V any](l, m *list[V]) (int, int, bool) {
	p := l.root.next
	for i := range 20 {
		if p == nil || p == &l.root {
			break
		}
		p.id = i + 1
		p = p.next
	}
	s := 0
	p = l.root.prev
	for range 20 {
		if p == nil || p == &l.root {
			break
		}
		s = s*3 + p.id
		p = p.prev
	}
	return s, l.root.id, &l.root == &m.root
}

// Ops runs the operations on two lists.
func Ops(ops []int8) (int, int, int, bool) {
	l, m := newList[int](), zero[int]()
	last := 0
	for _, x := range ops {
		switch {
		case x%3 == 0:
			if e := l.back(); e != nil {
				last = l.remove(e)
			}
		case x%2 == 0:
			m.pushFront(int(x))
		default:
			l.pushFront(int(x))
		}
	}
	a, _, same := sums(l, m)
	b, _, _ := sums(m, l)
	return a, b, last, same
}

// Panics takes an element of a list that is not ready, and the root of a nil list.
func Panics(null bool) int {
	l := zero[string]()
	if null {
		l = nil
	}
	return l.remove2()
}

func (l *list[V]) remove2() int {
	p := &l.root
	p.id++
	l.remove(l.root.next)
	return p.id
}

//lean:heap
type point struct{ x, y int }

//lean:heap
type span struct{ from, to point }

func (s *span) move(d int) {
	p := &s.from
	p.x += d
	s.to.x = p.x + s.to.y
	s.from.y, s.to.y = s.to.y, s.from.y+1
}

// Span has two nodes in one.
func Span(a, b int) (int, int, int, int) {
	s, t := new(span), &span{}
	s.to.y = a
	t.move(b)
	s.move(b)
	q := &s.to
	q.y++
	return s.from.x, s.to.x, s.to.y, t.to.x
}

// Takes has a parameter that the test cannot make yet.
func Takes(s *span) int { return s.from.x }
