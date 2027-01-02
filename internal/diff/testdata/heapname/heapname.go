// Package heapname gives a second name to a place in a node, while the path to the
// place does not change (issue #1096).
package heapname

type D struct{ v, w int }

//lean:heap
type P struct {
	n    int
	c    D
	xs   []int
	next *P
}

func node(n int) *P { return &P{n: n, xs: []int{1, 2}} }

func chain() *P { p := node(0); p.next = node(1); return p }

func bump(p *P) { p.n += 40; p.xs[1] = 7 }

func reads(p *P) int {
	if p.next == nil {
		return 0
	}
	return p.next.n
}

func Field() int { p := node(1); q := &p.n; p.n = 40; return *q }

func Write() int { p := node(1); q := &p.n; *q = 40; return p.n }

func Other() int { p := node(1); r := p; q := &p.n; r.n = 40; return *q }

func Called() int { p := chain(); q := &p.next.n; bump(p.next); return *q }

func Struct() int { p := node(1); q := &p.c.v; p.c = D{v: 3}; return *q }

func Element() int { p := node(1); q := &p.xs[1]; p.xs[1] = 9; return *q }

func ElementCall() int { p := node(1); q := &p.xs[1]; bump(p); return *q }

func Read() int { p := chain(); q := &p.next.n; n := reads(p); return *q + n }

// Before changes the path before the name.
func Before() int { p := chain(); p.next = node(5); q := &p.next.n; return *q }

// After changes the path after the last use.
func After() int { p := chain(); q := &p.next.n; x := *q; p.next = nil; return x }

// Local returns the address of a copy.
func Local() int { p := node(1); q := fresh(p); p.n = 40; return *q }

func fresh(p *P) *int { v := p.n; return &v }

//lean:heap
type M struct {
	m  map[string]*P
	is map[string]int
}

func dropInt(m *M) int { delete(m.is, "a"); return len(m.is) }

// Entry deletes from another map of the node.
func Entry() (int, int) {
	m := &M{m: map[string]*P{"a": node(1)}, is: map[string]int{"a": 1, "b": 2}}
	q := &m.m["a"].n
	n := dropInt(m)
	return *q, n
}
