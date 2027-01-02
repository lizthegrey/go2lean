package aliasok

import (
	"io"
	"sort"
	"strings"
)

type N struct {
	Val  int
	Next *N
}

type List struct {
	head *N
	size int
}

type P struct {
	x, y  int
	items []int
}

func (p *P) Inc() { p.x++ }

// Local: p is the place x. A write to x is seen through p.
func Local() int {
	x := P{x: 1}
	p := &x
	p.x = 5
	x.y = 7
	return p.x + p.y
}

// Field: p is the place s.n of a pointer parameter.
func Field(s *List) int {
	p := &s.size
	*p = 3
	*p += 1
	return s.size
}

// Elem: e is the place a[i0]; a new value of i does not move it.
func Elem(a []P, i int) int {
	e := &a[i]
	i = 0
	e.x = 9
	e.items = nil
	return a[1].x + e.x
}

// Method: a method with a pointer receiver on the alias writes the place.
func Method(a []P) int {
	e := &a[0]
	e.Inc()
	return a[0].x
}

// Head: n is the place l.head, a pointer value.
func Head(l *List) int {
	n := l.head
	if n == nil {
		return 0
	}
	n.Val = 3
	return l.head.Val
}

// Copy: q is the place p.
func Copy(p *N) int {
	q := p
	q.Val = 4
	return p.Val
}

// Window: w is the place a[i0:j0], written in place.
func Window(a []int, i, j int) int {
	w := a[i:j]
	w[0] = 4
	s := 0
	//lean:decreases j - i - k
	for k := 0; k < len(w); k++ {
		s += w[k]
	}
	return s + a[i]
}

// SortTail: an alias of a part as the argument of a call that writes it.
func SortTail(a []int) int {
	b := a[1:]
	sort.Ints(b)
	return a[1]
}

func sum(s []int) int {
	n := 0
	for _, x := range s {
		n += x
	}
	return n
}

// ReadTail: an alias of a part as the argument of a call that only reads it.
func ReadTail(a []int) int {
	b := a[1:]
	b[0] = 2
	return sum(b)
}

// InIf: an alias in the init statement of an if statement.
func InIf(l *List) int {
	if n := l.head; n != nil {
		n.Val = 1
	}
	return l.size
}

// Views: a part of a slice that is used at once, in a function that writes
// a slice.
func Views(a []int, bs []byte, parts []string) (int, string, string) {
	a[0] = len(a[1:])
	return a[1:][0], string(bs[1:]), strings.Join(parts[1:], ",")
}

type Buf struct {
	out       []byte
	head      [4]int
	tail      [4]int
	n         int
	limited   bool
	firstPart *P
}

// FieldSlice: b is the place h.out, a slice in a field (issue #1943).
func (h *Buf) FieldSlice(src []byte, i int) int {
	b := h.out
	if h.limited && i >= len(b) {
		return -1
	}
	b[i] = 1
	h.out[i]++
	sum8(b[i:])
	return i + copy(b[i:], src)
}

func sum8(b []byte) { b[0] += b[1] }

// TwoNames: two names and a value in one statement, and a write through each one in a
// loop.
func (h *Buf) TwoNames(k int) int {
	head, tail, n := &h.head, &h.tail, h.n
	//lean:decreases 4 - i
	for i := 0; i < 4; i++ {
		tail[i] = head[i]
		head[i] = n
		n++
	}
	h.n = n
	return tail[k]
}

// Chain: q is the place of a name.
func (h *Buf) Chain() int {
	p := h.firstPart
	q := &p.y
	p.x = 2
	*q = 3
	return h.firstPart.x + h.firstPart.y
}

// step writes through h.firstPart and h.out, and leaves both as they are.
func (h *Buf) step(i int) {
	h.firstPart.x = i
	h.out[i]++
	h.n++
}

// OverCall: p and b are the places h.firstPart and h.out after the call too, also in a
// function with a goto (issue #1969).
func (h *Buf) OverCall(i int) int {
	p, b := h.firstPart, h.out
	h.step(i)
	if p.x > 3 {
		goto end
	}
	p.y = 1
end:
	return p.x + int(b[i]) + h.n
}

func setAll(b []int, v int) {
	for i := range b {
		b[i] = v
	}
}

func total(b []int) int {
	n := 0
	for _, v := range b {
		n += v
	}
	return n
}

type Tab struct{ p *Parts }

type Parts struct {
	hash [16]int
	n    int
}

// ArrayParts: lo and hi are parts of the array in t.p, also in the function literal, and
// as the argument of a call (issue #1975).
func (t *Tab) ArrayParts(i, v int) int {
	lo, hi := t.p.hash[:8], t.p.hash[8:]
	put := func(i, v int) { hi[i] = v }
	lo[i] = v
	put(i, lo[i]+1)
	setAll(t.p.hash[2:4], v)
	setAll(hi, len(lo))
	return total(hi) + t.p.hash[i]
}

// ArrayKept: t is a place in a, also after a call writes a.
func ArrayKept(r io.Reader) byte {
	var a [4]byte
	t := a[1:]
	io.ReadFull(r, a[:])
	return t[0]
}

// ElemOfPart: o is the element pos of b, so an element of h.parts (issue #1984).
func (h *Opt) ElemOfPart(n, pos, v int) int {
	b := h.parts[:n]
	//lean:decreases pos
	for pos > 0 {
		o := &b[pos]
		o.x, v = v, o.x
		pos--
	}
	b[0].y = v
	return h.parts[1].x
}

type Opt struct{ parts []P }
