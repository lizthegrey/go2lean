// Package lengthkids has recursions into the children of a tree, which are in a slice, with
// length(t) as the measure (issue #1566). Each contract has the default proof, and those of the
// functions called Bad do not.
package lengthkids

import "cmp"

type Node struct {
	kids []*Node
	k    int
}

//lean:decreases length(n)
//lean:ensures true
func Sum(n *Node) int {
	if n == nil {
		return 0
	}
	s := n.k
	for _, c := range n.kids {
		s += Sum(c)
	}
	return s
}

//lean:decreases length(n)
//lean:ensures true
func Has(n *Node, k int) bool {
	if n == nil {
		return false
	}
	if n.k == k {
		return true
	}
	for i := range n.kids {
		if Has(n.kids[i], k) {
			return true
		}
	}
	return false
}

// First goes down the first child.
//
//lean:decreases length(n)
//lean:requires n != nil
//lean:ensures true
func First(n *Node) int {
	if len(n.kids) == 0 || n.kids[0] == nil {
		return n.k
	}
	return First(n.kids[0])
}

type Val struct {
	sub []Val
	k   int
}

//lean:requires v != nil
//lean:decreases length(v)
//lean:ensures true
func Depth(v *Val) int {
	d := 0
	for i := range v.sub {
		if e := Depth(&v.sub[i]); e > d {
			d = e
		}
	}
	return d
}

type B[K cmp.Ordered, V any] struct {
	keys []K
	vals []V
	kids *[]*B[K, V]
}

//lean:decreases length(b)
//lean:ensures true
func (b *B[K, V]) Size() int {
	if b == nil {
		return 0
	}
	s := len(b.keys)
	if b.kids == nil {
		return s
	}
	for _, c := range *b.kids {
		s += c.Size()
	}
	return s
}

type Mixed struct {
	left *Mixed
	more []*Mixed
}

//lean:decreases length(m)
//lean:ensures true
func Count(m *Mixed) int {
	if m == nil {
		return 0
	}
	n := 1 + Count(m.left)
	for _, c := range m.more {
		n += Count(c)
	}
	return n
}

type edges []edge
type edge struct {
	kids edges
	n    int
}

//lean:requires e != nil
//lean:decreases length(e)
//lean:ensures true
func Edge(e *edge) int {
	s := e.n
	for i := range e.kids {
		s += Edge(&e.kids[i])
	}
	return s
}

//lean:decreases length(n)
//lean:ensures true
func BadSame(n *Node) int {
	if n == nil {
		return 0
	}
	return BadSame(n) + 1
}

//lean:decreases length(n)
//lean:ensures true
func BadGrow(n *Node) int {
	if n == nil {
		return 0
	}
	return BadGrow(&Node{kids: []*Node{n}}) + 1
}

//lean:ensures n != nil ==> length(n) == 1
func BadOne(n *Node) bool { return n == nil }

type PV struct {
	kids *[]PV
	n    int
}

//lean:requires p != nil
//lean:decreases length(p)
//lean:ensures true
func Ptrs(p *PV) int {
	s := p.n
	if p.kids != nil {
		for i := range *p.kids {
			s += Ptrs(&(*p.kids)[i])
		}
	}
	return s
}

// Structs and fields with the names that the definitions in Lean use.
type a struct {
	s, i, h []a
	c       *a
	sizeOf  []*a
}

type Slice struct {
	Array []*Slice
	some  *[]Slice
	none  []Slice
	n     int
}

type Option[f, x any] struct {
	List []Option[f, x]
	next *Option[f, x]
	v    f
	w    x
	m    map[string]int
	g    func(f) x
}

type T struct {
	chainLength []*T
	k           int
}

type U struct {
	kids []*U
	bad  map[string]U
	arr  [2]int
	e    error
	an   any
}

func (u *U) chainLength_elem() int { return 1 }

//lean:decreases length(t)
//lean:ensures true
func F(t *a) int {
	if t == nil {
		return 0
	}
	n := F(t.c)
	for _, x := range t.sizeOf {
		n += F(x)
	}
	for j := range t.i {
		n += F(&t.i[j])
	}
	return n
}

//lean:decreases length(t)
//lean:ensures true
func G[f, x any](t *Option[f, x]) int {
	if t == nil {
		return 0
	}
	n := G(t.next)
	for j := range t.List {
		n += G(&t.List[j])
	}
	return n
}

//lean:ensures result == t.n
func H(t Slice) int { return t.n }

//lean:ensures result == t.k
func I(t T) int { return t.k }

//lean:ensures true
func J(t *U) int { return t.chainLength_elem() }

// The method has the name of the definition.
//
//lean:ensures result == 1
func (n *Node) chainLength() int { return 1 }

//lean:ensures result == 1
func Name(n *Node) int { return n.chainLength() }
