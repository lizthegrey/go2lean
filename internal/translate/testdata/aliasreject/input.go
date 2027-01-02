package aliasreject

type N struct {
	Val  int
	Next *N
}

type List struct {
	head *N
}

// RootSet: x gets a new value while p still names it.
func RootSet(a []int) int {
	p := &a[0]
	a = []int{1}
	*p = 2
	return a[0]
}

// Grow: an append to the root may move its elements.
func Grow(a []int) int {
	e := &a[0]
	a = append(a, 1)
	*e = 2
	return a[0]
}

// HeadSet: l.head gets a new node while n still names the old one.
func HeadSet(l *List) int {
	n := l.head
	l.head = &N{}
	n.Val = 7
	return l.head.Val
}

// Returned: the alias escapes the function.
func Returned(a []int) *int {
	p := &a[0]
	*p = 1
	return p
}

// Stored: the alias is kept in a struct.
func Stored(l *List, n *N) {
	m := l.head
	m.Val = 1
	n.Next = m
}

// Closure: the alias is used in a function literal.
func Closure(a []int) func() {
	p := &a[0]
	*p = 1
	return func() { *p = 2 }
}

// Other: a second alias writes the place the first one depends on.
func Other(l *List) int {
	n := l.head
	m := l
	m.head = &N{}
	n.Val = 7
	return l.head.Val
}

// AddrOf: the address of the root is taken while the alias lives.
func AddrOf(a []int) int {
	e := &a[0]
	q := &a
	*q = nil
	*e = 1
	return len(a)
}

// Reassigned: the alias gets a new value.
func Reassigned(a, b []int) int {
	p := &a[0]
	*p = 1
	p = &b[0]
	*p = 2
	return a[0]
}

// RangePart: a range over a part of a slice.
func RangePart(a []int) int {
	w := a[1:]
	w[0] = 1
	s := 0
	for _, v := range w {
		s += v
	}
	return s
}

// FieldSet: the field gets another slice while the name lives (issue #1943).
func FieldSet(s *Box2) int {
	b := s.out
	b[0] = 1
	s.out = []int{5}
	return b[0]
}

// Through: a write through one name changes the path of the other.
func Through(s *Box2) int {
	p, q := &s.n, &s.n.Val
	*q = 1
	*p = &N{}
	return *q
}

type Box2 struct {
	out []int
	n   *N
}

// renew writes through both fields, and then gives each a new value (issue #1969).
func (s *Box2) renew() {
	s.n.Val = 1
	s.out[0] = 2
	s.n = &N{}
	s.more()
}

func (s *Box2) more() { s.out = []int{5} }

func (s *Box2) PtrOverCall() int {
	n := s.n
	s.renew()
	return n.Val
}

func (s *Box2) SliceOverCall() int {
	b := s.out
	s.renew()
	return b[0]
}

type Tab struct {
	p, q *Parts
	out  []int
}

type Parts struct{ hash [16]int }

// ArrayMoved: t.p is another array after hi was made (issue #1975).
func (t *Tab) ArrayMoved() int {
	hi := t.p.hash[8:]
	t.p = t.q
	hi[0] = 1
	return t.p.hash[8]
}

// ArrayKept: t.out is a second name for the elements.
func (t *Tab) ArrayKept() int {
	lo := t.p.hash[:8]
	t.out = lo
	lo[0] = 1
	return t.out[0]
}

func (t *Tab) keep(b []int) {
	b[0] = 1
	t.out = b
}

func (t *Tab) ArrayKeptByCall() { t.keep(t.p.hash[:8]) }

func (t *Tab) both(b []int) int {
	t.p.hash[0] = 1
	return b[0]
}

// ArrayTwice: the call writes the array through its receiver, and reads b.
func (t *Tab) ArrayTwice() int { return t.both(t.p.hash[:8]) }

// ArrayAppend writes t.p.hash[8] in Go.
func (t *Tab) ArrayAppend() int {
	lo := t.p.hash[:8]
	lo[0] = 1
	lo = append(lo, 2)
	return t.p.hash[8]
}

type Opt struct{ parts []N }

// ElemMoved: o is an element of the old slice (issue #1984).
func (h *Opt) ElemMoved() int {
	b := h.parts[1:]
	o := &b[0]
	h.parts = append(h.parts, N{})
	o.Val = 1
	return h.parts[1].Val
}
