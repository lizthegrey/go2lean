// Package heapsearch has function literals of sort.Search that read the heap
// (issue #90).
package heapsearch

import "sort"

type E struct {
	k int
	v *L
}

//lean:heap
type L struct{ n int }

//lean:heap
type N struct {
	n  int
	es []E
	m  map[int]int
}

func find(p *N, k int) int {
	num := len(p.es)
	i := sort.Search(num, func(i int) bool { return p.es[i].k >= k })
	if i < num && p.es[i].k == k {
		return p.es[i].v.n
	}
	return -1
}

func update(p *N, k int, v *L) {
	num := len(p.es)
	idx := sort.Search(num, func(i int) bool { return p.es[i].k >= k })
	if idx < num && p.es[idx].k == k {
		p.es[idx].v = v
		return
	}
	p.es = append(p.es, E{k, v})
}

func Two() int {
	p := &N{}
	a, b := &L{1}, &L{2}
	update(p, 1, a)
	update(p, 3, a)
	update(p, 5, b)
	a.n = 7
	update(p, 3, b)
	b.n = 9
	return find(p, 1)*10000 + find(p, 3)*1000 + find(p, 5)*100 + find(p, 4)
}

func Loop(xs []int) int {
	p, s := &N{n: 3}, 0
	for _, x := range xs {
		p.n = x
		i := sort.Search(10, func(i int) bool { return i >= p.n })
		p.n = 100
		s = s*11 + i
	}
	return s
}

func NilIn() int {
	var p *N
	i := sort.Search(4, func(i int) bool { return p.n > i })
	return i
}

func NilUnused() int {
	var p *N
	i := sort.Search(0, func(i int) bool { return p.n > i })
	return i
}

func Self(x int) int {
	i := 2
	p := &L{x}
	i = sort.Search(9, func(j int) bool { return j*2 >= p.n })
	p = &L{3}
	return i + p.n
}

func Plain(xs []int, k int) int {
	i := sort.Search(len(xs), func(i int) bool { return xs[i] >= k })
	xs = []int{1}
	k = 0
	return i + len(xs) + k
}

func Post(x int) int {
	p, s := &L{x}, 0
	//lean:decreases 5 - i
	for i := sort.Search(5, func(j int) bool { return j >= p.n }); i < 5; i = i + 1 {
		p.n++
		if j := sort.Search(9, func(j int) bool { return j >= p.n }); j > 2 {
			s += j
		}
	}
	return s
}

// Lifted: the code only calls f, so f is a function, and it reads the heap at its call.
func Lifted(x int) int {
	p := &L{x}
	f := func() int {
		i := sort.Search(9, func(i int) bool { return i >= p.n })
		return i
	}
	p.n = 4
	return f()
}

//lean:heap
type R struct {
	n    int
	next *R
}

type P struct {
	k int
	p *R
}

// Compare compares structs that hold addresses (issue #1641).
func Compare(x int) (bool, bool, bool) {
	a, b := &R{n: x}, &R{n: x}
	a.next = b
	return P{1, a} == P{1, a}, P{1, a} == P{1, b}, P{x, a.next} != P{x, b}
}

type edge struct {
	label byte
	node  *node
}

//lean:heap
type node struct {
	val   int
	edges []edge
}

func (n *node) addEdge(e edge) { n.edges = append(n.edges, e) }

func (n *node) getEdge(label byte) *node {
	num := len(n.edges)
	idx := sort.Search(num, func(i int) bool {
		return n.edges[i].label >= label
	})
	if idx < num && n.edges[idx].label == label {
		return n.edges[idx].node
	}
	return nil
}

func (n *node) updateEdge(label byte, node *node) {
	num := len(n.edges)
	idx := sort.Search(num, func(i int) bool {
		return n.edges[i].label >= label
	})
	if idx < num && n.edges[idx].label == label {
		n.edges[idx].node = node
		return
	}
	panic("replacing missing edge")
}

func Get(root *node, s []byte) int {
	n := root
	for _, b := range s {
		n = n.getEdge(b)
		if n == nil {
			return -1
		}
	}
	return n.val
}

func Insert(root *node, s []byte, v int) {
	n := root
	for _, b := range s {
		c := n.getEdge(b)
		if c == nil {
			c = &node{}
			n.addEdge(edge{b, c})
		}
		n = c
	}
	n.val = v
}

// Radix looks edges up as go-radix does: node, the literal and the search are its code.
func Radix() (int, int, int) {
	r := &node{}
	Insert(r, []byte("ab"), 3)
	Insert(r, []byte("ac"), 4)
	return Get(r, []byte("ab")), Get(r, []byte("ac")), Get(r, []byte("ad"))
}
