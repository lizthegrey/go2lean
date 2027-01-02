// Package heapsearchreject has function literals that read the heap where the model
// would not know which heap they see (issue #90).
package heapsearchreject

import "sort"

//lean:heap
type N struct {
	n    int
	es   []int
	m    map[int]int
	next *N
}

func inc(p *N) int { p.n++; return p.n }
func get(p *N) int { return p.n }

var g int

func setg() { g++ }

func CallInN(p *N) int     { i := sort.Search(inc(p), func(i int) bool { return i >= p.n }); return i }
func Sum(p *N) int         { return inc(p) + sort.Search(9, func(i int) bool { return i >= p.n }) }
func Writes(p *N) int      { i := sort.Search(9, func(i int) bool { p.n++; return i >= 3 }); return i }
func CallsWriter(p *N) int { i := sort.Search(9, func(i int) bool { return i >= inc(p) }); return i }
func Deletes(p *N) int {
	i := sort.Search(9, func(i int) bool { delete(p.m, i); return i >= p.n })
	return i
}
func Value(p *N) int {
	f := func(i int) bool { return i >= p.n }
	p.n = 5
	i := sort.Search(9, f)
	return i
}
func CallsReader(p *N) int { i := sort.Search(9, func(i int) bool { return i >= get(p) }); return i }
func Two(p *N) int {
	i, j := sort.Search(9, func(i int) bool { return i >= p.n }), inc(p)
	return i + j
}
func Beside(p *N) int  { i := sort.Search(9, func(i int) bool { return i >= p.n }) + inc(p); return i }
func Field(p *N) int   { p.n = sort.Search(9, func(i int) bool { return i >= p.n }); return p.n }
func NewNode(p *N) int { i := sort.Search(9, func(i int) bool { return i >= (&N{n: 3}).n }); return i }
func WritesLocal(p *N) int {
	q := p
	i := sort.Search(9, func(i int) bool { q = p.next; return i >= p.n })
	return i + q.n
}
func Nested(p *N) int {
	i := sort.Search(9, func(i int) bool { return i >= p.n && func() bool { p.n++; return true }() })
	return i
}
func Global(p *N) int    { i := sort.Search(9, func(i int) bool { return i >= p.n+g }); setg(); return i }
func AddAssign(p *N) int { i := 9; i += sort.Search(9, func(i int) bool { return i >= p.n }); return i }
func Deferred(p *N) int {
	defer sort.Search(9, func(i int) bool { return i >= p.n })
	p.n = 1
	return 0
}
func Var(p *N) int { var i int = sort.Search(9, func(i int) bool { return i >= p.n }); return i }

// Rebinds writes a variable of its literal in the same statement.
func Rebinds(k int) int { k = sort.Search(9, func(i int) bool { return i >= k }); return k }

// Address takes the address of a field.
func Address(p *N) int {
	i := sort.Search(9, func(i int) bool { return i >= *(&p.n) })
	return i
}
