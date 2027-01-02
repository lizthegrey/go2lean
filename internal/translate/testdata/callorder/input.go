// Package callorder has two or more calls that write in one assignment or return. Go makes the
// calls from left to right (issue #1566).
package callorder

type Stack struct{ n int }

//lean:requires s != nil && s.n < 1000
//lean:ensures s != nil && s.n == old(s.n)+1 && result == s.n
func (s *Stack) Push() int {
	s.n++
	return s.n
}

//lean:requires s != nil && s.n < 900
//lean:ensures s.n == old(s.n)+2
func Define(s *Stack) int {
	x, y := s.Push(), s.Push()
	return x + 0*y
}

//lean:requires s != nil && s.n < 900
func Return(s *Stack, k int) (int, int, int) { return s.Push(), k + 1, s.Push() }

// Again gives x its value after the two calls, as the second has the old one as its argument.
//
//lean:requires s != nil && s.n < 900
func Again(s *Stack, xs []int) int {
	x := 1
	x, y := set(xs, x), set(xs, x+1)
	x, y = set(xs, y%7), set(xs, x)
	_, z := s.Push(), s.Push()
	return x + y + z
}

func set(xs []int, i int) int {
	if 0 <= i && i < len(xs) {
		xs[i] = 0
		return 1
	}
	return 2
}

func bump(p *int) int {
	if p == nil {
		return 0
	}
	*p = 7
	return 8
}

// Address has the address of a variable as an argument, and a method of a struct.
func Address(k int) int {
	x := k
	a, b := bump(&x), bump(&x)
	var s Stack
	c, d := s.Push(), s.Push()
	return a + b + c + d + x
}

//lean:heap
type Node struct {
	next *Node
	id   int
}

type Graph struct{ nodes map[int]*Node }

//lean:may_panic
func (g *Graph) Add(id int) *Node {
	if n, ok := g.nodes[id]; ok {
		return n
	}
	n := &Node{id: id}
	g.nodes[id] = n
	return n
}

//lean:may_panic
func (g *Graph) Edge(a, b int) {
	x, y := g.Add(a), g.Add(b)
	x.next = y
	x.next, y.next = g.Add(a+1), g.Add(b/2)
}

//lean:may_block
func find(n *Node) *Node {
	for n.next != nil {
		n = n.next
	}
	return n
}

//lean:may_block
func Union(a, b *Node) {
	ra, rb := find(a), find(b)
	if ra != rb {
		ra.next = rb
	}
}

//lean:may_panic
func (n *Node) Push(id int) *Node {
	n.next = &Node{id: id, next: n.next}
	return n.next
}

// Methods calls methods of two nodes, and writes the nodes.
//
//lean:may_panic
func Methods(a, b *Node) {
	a.next, b.next = b.Push(1), a.Push(2)
	a, b = b.Push(3), a.Push(4)
	a.id = b.id
}
