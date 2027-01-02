// Package heapnamereject gives a second name to a place in a node, and the name
// lives longer than the place: a result (issue #1095), and a name whose path
// changes (issue #1096).
package heapnamereject

type D struct{ v, w int }

//lean:heap
type P struct {
	n    int
	c    D
	a    [3]int
	xs   []int
	next *P
}

type B struct{ p *P }

//lean:ensures true
func (p *P) Struct() *D { return &p.c }

//lean:ensures true
func (p *P) Inner() *int { return &p.c.v }

//lean:ensures true
func Array(p *P) *int { return &p.a[1] }

//lean:ensures true
func Slice(p *P) *int { return &p.xs[1] }

//lean:ensures true
func Two(p *P) (int, *int) { return 1, &p.n }

//lean:ensures true
func Cond(p *P, b bool) *int {
	if b {
		return &p.n
	}
	return nil
}

//lean:ensures true
func Next(p *P) *int { return &p.next.n }

//lean:ensures true
func Holder(b *B) *int { return &b.p.n }

func node(n int) *P { return &P{n: n, xs: []int{1, 2}} }

func chain() *P { p := node(0); p.next = node(1); return p }

//lean:ensures true
func Root() int { p := node(1); q := &p.n; p = node(3); return *q }

//lean:ensures true
func Swap() int { p, r := node(1), node(3); q := &p.n; p, r = r, p; return *q + r.n }

//lean:ensures true
func Walk() int { p := chain(); q := &p.next.n; p = p.next; return *q }

//lean:ensures true
func Path() int { p := chain(); q := &p.next.n; p.next = node(3); return *q }

//lean:ensures true
func PathOther() int { p := chain(); r := p; q := &p.next.n; r.next = node(3); return *q }

func set(r *P) { r.next = node(3) }

func deep(r *P) { set(r) }

//lean:ensures true
func PathCall() int { p := chain(); q := &p.next.n; deep(p); return *q }

func grow(r *P) { r.xs = append(r.xs, 3) }

//lean:ensures true
func Header() int { p := node(1); r := p; q := &p.xs[1]; r.xs = []int{3, 3}; return *q }

//lean:ensures true
func HeaderCall() int { p := node(1); q := &p.xs[1]; grow(p); return *q }

func put(x *[]int) { *x = []int{3, 3} }

func putIn(r *P) { put(&r.xs) }

//lean:ensures true
func HeaderAddr() int { p := node(1); q := &p.xs[1]; putIn(p); return *q }

//lean:trusted
//lean:ensures true
func trusted(r *P) {}

//lean:ensures true
func Trusted() int { p := chain(); q := &p.next.n; trusted(p); return *q }

//lean:ensures true
func Held() int { b := B{node(1)}; q := &b.p.n; b.p = node(3); return *q }

//lean:ensures true
func Loop() int {
	p, s := chain(), 0
	//lean:decreases 2 - i
	for i := 0; i < 2; i++ {
		q := &p.next.n
		p.next = node(7)
		s += *q
	}
	return s
}

//lean:heap
type R struct{ ps []*P }

// Element changes the node in an element of a slice.
//
//lean:ensures true
func Element() int {
	r := &R{ps: []*P{node(1), node(2)}}
	s := r
	q := &r.ps[1].n
	s.ps[1] = node(3)
	return *q
}

//lean:heap
type M struct {
	m  map[string]*P
	is map[string]int
}

func drop(m *M) { delete(m.m, "a") }

// Entry takes the node out of the map in a called function.
//
//lean:ensures true
func Entry() int { m := &M{m: map[string]*P{"a": node(1)}}; q := &m.m["a"].n; drop(m); return *q }

func dropOther(m *M) { delete(m.m, "b") }

// EntryOther changes another entry: go2lean does not compare the keys.
//
//lean:ensures true
func EntryOther() int {
	m := &M{m: map[string]*P{"a": node(1)}}
	q := &m.m["a"].n
	dropOther(m)
	return *q
}

type S struct{ next *P }

//lean:heap
type W struct{ s S }

func (s *S) setn() { s.next = node(9) }

func method(w *W) { w.s.setn() }

// PathMethod changes the path by a method with a pointer receiver.
//
//lean:ensures true
func PathMethod() int {
	w := &W{s: S{next: node(4)}}
	q := &w.s.next.n
	method(w)
	return *q
}
