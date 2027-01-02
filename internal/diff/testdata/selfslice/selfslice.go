// Package selfslice has structs that contain themselves through a slice: trees with any number of
// children (issue #1566).
package selfslice

type Node struct {
	kids []*Node
	k    int
}

//lean:may_panic
func (n *Node) Add(k int) { n.kids = append(n.kids, &Node{k: k}) }

//lean:may_panic
func Build(a, b int) int {
	n := &Node{k: a}
	n.Add(b)
	n.Add(a + b)
	n.kids[0].Add(7)
	n.kids[0].kids[0].k += n.kids[1].k
	n.kids[1].kids = []*Node{&Node{k: 1}, &Node{k: 2, kids: []*Node{&Node{k: 3}}}}
	return n.kids[0].kids[0].k + len(n.kids) + n.kids[1].kids[1].kids[0].k
}

type Val struct {
	name string
	sub  []Val
}

//lean:may_panic
func Vals(s string, i uint8) (int, string) {
	v := Val{name: s, sub: []Val{{name: "a"}, {"b", []Val{{name: s}}}}}
	v.sub[1].sub[0].name += "x"
	v.sub = append(v.sub, Val{})
	w := v.sub[i%3]
	w.name = "q"
	return len(v.sub[i%3].sub), v.sub[i%3].name + v.sub[1].sub[0].name + w.name
}

type G[K comparable, V any] struct {
	keys []K
	vals []V
	kids *[]*G[K, V]
}

//lean:may_panic
func (g *G[K, V]) leaf() bool { return g.kids == nil }

//lean:may_panic
func (g *G[K, V]) split(k K, v V) {
	if g.leaf() {
		g.kids = new([]*G[K, V])
	}
	*g.kids = append(*g.kids, &G[K, V]{keys: []K{k}, vals: []V{v}})
}

//lean:may_panic
func Gen(a, b int) (int, int, bool) {
	var g G[int, string]
	g.split(a, "x")
	g.split(b, "y")
	(*g.kids)[1].split(a+b, "z")
	(*g.kids)[0].keys[0]++
	return (*(*g.kids)[1].kids)[0].keys[0], (*g.kids)[0].keys[0], (*g.kids)[0].leaf()
}

type Tree struct {
	root *Node
	all  []*Node
}

//lean:may_panic
func Hold(a int) (int, int) {
	t := Tree{root: &Node{}}
	t.root.Add(a)
	t.root.kids[0].k++
	t.all = append(t.all, &Node{k: 4, kids: []*Node{&Node{k: a}}})
	t.all[0].kids[0].k *= 2
	return t.root.kids[0].k, t.all[0].kids[0].k
}

//lean:decreases d
func Sum(n *Node, d uint) int {
	if n == nil || d == 0 {
		return 0
	}
	s := n.k
	for _, c := range n.kids {
		s += Sum(c, d-1)
	}
	return s
}

//lean:ensures true
func Walk(a, b int) int {
	n := &Node{k: a, kids: []*Node{&Node{k: b}, &Node{k: 1, kids: []*Node{&Node{k: a}, nil}}}}
	return Sum(n, 5)
}

// A slice type with a name.
type edges []edge

type edge struct {
	kids edges
	n    int
}

func (e edges) Len() int { return len(e) }

//lean:may_panic
func Edges(a int) (int, int) {
	e := edge{kids: edges{{n: a}, {kids: edges{{n: 3}}}}}
	e.kids[1].kids[0].n += a
	e.kids = append(e.kids, edge{nil, a})
	return e.kids[1].kids[0].n, e.kids.Len()
}

//lean:may_panic
func Move(a int8) (int, int) {
	n := &Node{kids: []*Node{&Node{k: int(a)}, &Node{k: 2}, &Node{k: 3, kids: []*Node{nil}}}}
	n.kids[0], n.kids[1] = n.kids[1], n.kids[0]
	n.kids[0].k += 9
	n.kids = n.kids[1:]
	n.kids[int(a)%3].k++
	return n.kids[0].k, n.kids[1].k
}

// The fields mk and rec have the names of parts of a Lean structure.
type odd struct {
	mk, rec []odd
	where   []odd
	n       int
}

//lean:may_panic
func Names(a int) int {
	o := odd{mk: []odd{{n: a}}, where: []odd{{}, {n: 2}}}
	o.mk[0].n++
	o.rec = append(o.rec, odd{n: 5})
	return o.mk[0].n + o.rec[0].n + o.where[1].n
}

// Copies moves elements with copy, with no node that reaches itself.
//
//lean:may_panic
func Copies(a int8) (int, int) {
	n := &Node{kids: []*Node{&Node{k: int(a)}, &Node{k: 2, kids: []*Node{&Node{k: 7}}}, &Node{k: 3}}}
	copy(n.kids, n.kids[1:])
	m := &Node{kids: []*Node{&Node{k: 1, kids: []*Node{&Node{k: int(a)}}}, &Node{k: 5}}}
	copy(m.kids, m.kids[0].kids)
	return n.kids[0].k + n.kids[1].k, m.kids[0].k + m.kids[1].k
}

// Siblings copies a part of the value to another part, which is not above it.
//
//lean:may_panic
func Siblings(a int8) int {
	n := &Node{kids: []*Node{&Node{k: 1, kids: []*Node{nil}}, &Node{k: int(a)}}}
	copy(n.kids[0].kids, []*Node{n.kids[1]})
	return n.kids[0].kids[0].k
}

// Element appends an element of the slice to it.
//
//lean:may_panic
func Element(s string) (int, int) {
	v := Val{name: "a", sub: []Val{{name: "b"}, {name: s}}}
	v.sub = append(v.sub, v.sub[1])
	return len(v.sub), len(v.sub[2].name)
}

type twoVals struct {
	v, w Val
}

// Other appends a struct to a field of the one beside it.
//
//lean:may_panic
func Other(s string) int {
	x := twoVals{v: Val{name: s}}
	x.w.sub = append(x.w.sub, x.v)
	return len(x.w.sub[0].name)
}

// Grow appends a copy of the struct to its own field.
//
//lean:may_panic
func Grow(s string) (int, int) {
	v := Val{name: s, sub: []Val{{name: "b"}, {name: "cc"}}}
	t := v
	v.sub = append(v.sub, t)
	return len(v.sub[2].sub), len(v.sub[2].name)
}
