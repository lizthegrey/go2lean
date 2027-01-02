// Package heapself has //lean:heap types that reach themselves in a slice, a map, an
// array, a struct or another marked type (issue #90): Lean has no such structure, so
// their addresses have a tag of their own.
package heapself

//lean:heap
type T struct {
	n    int
	kids []*T
}

//lean:heap
type M struct {
	n    int
	m    map[string]*M
	a    [2]*M
	p    pair
	next *M
}

type pair struct{ l, r *M }

//lean:heap
type A struct {
	n int
	b *B
}

//lean:heap
type B struct {
	n  int
	as []*A
	up *A
}

type ts []*W

//lean:heap
type W struct {
	Tag int
	ks  ts
}

func Kids(t *T, u *T) int {
	t.kids = append(t.kids, u, u)
	t.kids[0].n++
	if len(t.kids) > 2 {
		t.kids[2] = t
	}
	s := 0
	for _, k := range t.kids {
		if k != nil {
			s = s*3 + k.n
		}
	}
	return s
}

func AB(a *A, b *B) int {
	b.as = append(b.as, a)
	a.b = b
	b.up = a
	a.b.as[0].n = 7
	b.up.b.n++
	return a.n + b.n + len(a.b.up.b.as)
}

func Maps() int {
	x, y := &M{n: 1}, &M{n: 2, m: map[string]*M{}}
	y.m["x"] = x
	y.a[1] = y
	y.p = pair{x, y}
	x.next = y
	y.p.r.n = 5
	y.p.l.n += 10
	y.a[1].a[1].n++
	return y.n*100 + x.n + x.next.m["x"].n
}

func Eq(t *T) bool {
	u := &T{n: t.n}
	u.kids = append(u.kids, t)
	return u.kids[0] == t && u != t
}

func Ws() int {
	w := &W{Tag: 1}
	w.ks = append(w.ks, w, new(W))
	w.ks[1].Tag = 4
	w.ks[0].Tag = 3
	return w.Tag*10 + w.ks[1].Tag
}

func Nil() int { t := &T{}; var z *T; t.kids = append(t.kids, z); return t.kids[0].n }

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
	for i := range n.edges {
		if n.edges[i].label == label {
			return n.edges[i].node
		}
	}
	return nil
}

func (n *node) updateEdge(label byte, c *node) {
	for i := range n.edges {
		if n.edges[i].label == label {
			n.edges[i].node = c
			return
		}
	}
	panic("missing")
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

// Radix has two branches.
func Radix() (int, int, int) {
	r := &node{}
	Insert(r, []byte("ab"), 3)
	Insert(r, []byte("ac"), 4)
	return Get(r, []byte("ab")), Get(r, []byte("ac")), Get(r, []byte("ad"))
}

// SharedEdge has one node in two edges, and then an edge to the node itself.
func SharedEdge() int {
	r, c := &node{}, &node{val: 1}
	r.addEdge(edge{1, c})
	r.addEdge(edge{2, c})
	c.val = 9
	r.updateEdge(2, r)
	return Get(r, []byte{1}) + Get(r, []byte{2, 2, 1})
}
