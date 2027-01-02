// Package p has programs with a //lean:heap node in a node. TestInnerNodesRun runs each
// C function and what lowerInnerNodes makes of it in Go.
package p

//lean:heap
type node[K comparable, V any] struct {
	next, prev *node[K, V]
	list       *list[K, V]
	key        K
	val        V
	tags       [2]int
}

func (n *node[K, V]) self() *node[K, V] { return n }

func (n node[K, V]) value() V { return n.val }

func (n *node[K, V]) link(p *node[K, V]) { n.next, n.prev = p, p }

//lean:heap
type list[K comparable, V any] struct {
	len  int
	root node[K, V]
	name string
}

func (l *list[K, V]) init() *list[K, V] {
	l.root.next = &l.root
	(*l).root.prev = &(l.root)
	l.len = 0
	return l
}

func (l *list[K, V]) lazy() {
	if l.root.next == nil {
		l.init()
	}
}

func (l *list[K, V]) insert(e, at *node[K, V]) *node[K, V] {
	e.prev = at
	e.next = at.next
	e.prev.next = e
	e.next.prev = e
	e.list = l
	l.len++
	return e
}

func (l *list[K, V]) front(k K, v V) *node[K, V] {
	l.lazy()
	return l.insert(&node[K, V]{key: k, val: v}, &l.root)
}

func (l *list[K, V]) back() *node[K, V] {
	if p := l.root.prev; l.len > 0 && p != &l.root {
		return p
	}
	return nil
}

func (l *list[K, V]) remove(e *node[K, V]) V {
	e.prev.next, e.next.prev = e.next, e.prev
	e.next, e.prev, e.list = nil, nil, nil
	l.len--
	return e.val
}

func (n *node[K, V]) before() *node[K, V] {
	if p := n.prev; n.list != nil && p != &n.list.root {
		return p
	}
	return nil
}

func (l *list[K, V]) vals() (out []V) {
	for e := l.back(); e != nil; e = e.before() {
		out = append(out, e.val)
	}
	return out
}

func make2[K comparable, V any](n int) *list[K, V] {
	if n%2 == 0 {
		return new(list[K, V])
	}
	return &(list[K, V]{name: "odd", len: n - n})
}

//lean:heap
type point struct{ x, y int }

//lean:heap
type span struct{ from, to point }

// embeds has a promoted root.
type embeds struct {
	*list[string, int]
	n int
}

var shared = new(span)

var many = map[string]*list[int, int]{"a": new(list[int, int])}

// C01 runs the operations of s on two lists.
func C01(a, b int, s []int) (int, []int) {
	l, m := make2[int, int](a), make2[int, int](b).init()
	for i, x := range s {
		switch {
		case x%4 == 0 && l.len > 0:
			l.remove(l.back())
		case x%2 == 0:
			m.front(x, i)
		default:
			l.front(i, x)
		}
	}
	return l.len*100 + m.len, append(l.vals(), m.vals()...)
}

// C02 has a nil list: the address of its root panics.
func C02(a, b int, s []int) (int, []int) {
	var l *list[int, int]
	if a > 0 {
		l = new(list[int, int])
	}
	p := &l.root
	p.val = b
	return l.root.val, nil
}

// C03 compares the addresses of two lists, and of one list at two times.
func C03(a, b int, s []int) (int, []int) {
	l, m := make2[int, int](a), make2[int, int](b)
	p := &l.root
	l.front(1, 2)
	l.len = b
	out := 0
	for i, ok := range []bool{p == &l.root, p == &m.root, &l.root == &m.root, (*list[int, int])(l).root.self() == p} {
		if ok {
			out += 1 << i
		}
	}
	return out, nil
}

// C04 has two nodes of a type with no parameters, in a list with a node of its own.
func C04(a, b int, s []int) (int, []int) {
	t := &span{}
	t.from.x, t.to.x = a, b
	p, q := &t.from, &t.to
	p.y, q.y = q.x, p.x
	*p = point{p.y, p.x}
	shared.to.x = a
	shared.from.x = b
	return shared.to.x - shared.from.x, []int{t.from.x, t.from.y, t.to.x, t.to.y}
}

// C05 uses the promoted field, a method with a value receiver, and a field of an array.
func C05(a, b int, s []int) (int, []int) {
	e := embeds{new(list[string, int]), a}
	e.root.val = b
	e.root.tags[1] = a
	(&e.root).tags[0]++
	e.root.link(&e.list.root)
	f := e.root.self
	e.root.val++
	return e.root.value() + f().tags[1], []int{e.root.tags[0], e.root.next.val}
}

// C06 makes a list in a literal.
func C06(a, b int, s []int) (int, []int) {
	x := a
	n := func() *span { return new(span) }()
	n.to.x = x
	return n.from.x + n.to.x, nil
}
