// Package heapslice compares the uses of a slice of a //lean:heap node that give nothing else its
// memory with Go (TestHeapSlice).
package heapslice

//lean:heap
type Node struct {
	N    int
	S    []int
	Kids []*Node
}

// Split gives the kids from i to a new node, and keeps the others.
func Split(n *Node, i int) *Node {
	r := &Node{}
	r.Kids = append([]*Node(nil), n.Kids[i:]...)
	n.Kids = n.Kids[:i]
	return r
}

// Halves makes two nodes with the parts in their literals.
func Halves(n *Node, i int) (*Node, *Node) {
	l := &Node{Kids: append([]*Node(nil), n.Kids[:i]...)}
	r := &Node{Kids: append([]*Node{l}, n.Kids[i:]...), S: append([]int{1}, n.S...)}
	return l, r
}

func Insert(n *Node, i int, k *Node) {
	n.Kids = append(n.Kids, nil)
	copy(n.Kids[i+1:], n.Kids[i:])
	n.Kids[i] = k
}

func Delete(n *Node, i int) {
	copy(n.Kids[i:], n.Kids[i+1:])
	n.Kids[len(n.Kids)-1] = nil
	n.Kids = n.Kids[:len(n.Kids)-1]
}

// Merge appends the kids of m, which can be n.
func Merge(n, m *Node) {
	n.Kids = append(n.Kids, m.Kids...)
	n.S = append(n.S, m.S[1:]...)
}

// Move copies between two nodes, which can be one.
func Move(n, m *Node, i int) int {
	c := copy(n.S[i:], m.S)
	return c
}

// Local copies to and from variables.
func Local(n *Node, xs []int) int {
	var a []int
	a = append(a, n.S...)
	b := append([]int(nil), n.S[:len(n.S)]...)
	copy(a, n.S)
	c := copy(n.S, xs)
	a = append(a, b...)
	r := c
	for _, x := range a {
		r = 3*r + x
	}
	return r
}

// Front drops the first element: a later append has no second name for the memory.
func Front(n *Node, x int) {
	n.S = n.S[1:]
	n.S = append(n.S, x)
}

// Run uses them all on a few nodes, and gives what each node has.
func Run(a, b, c, i int, same bool) []int {
	n := &Node{S: []int{a, b, c}, Kids: []*Node{&Node{N: a}, &Node{N: b}, &Node{N: c}}}
	i = i & 3
	m := Split(n, i)
	m.S = append(m.S, c, a)
	if same {
		m = n
	}
	if len(n.Kids) > 1 {
		Insert(n, i&1, &Node{N: 99})
	}
	l, r := Halves(n, len(n.Kids)/2)
	if len(m.Kids) > 0 {
		Delete(m, 0)
	}
	Merge(m, n)
	Merge(m, m)
	Front(m, 7)
	Front(n, 8)
	var out []int
	x := Move(n, m, 1)
	out = append(out, x)
	x = Local(n, []int{5, 6})
	out = append(out, x)
	out = append(out, n.S...)
	out = append(out, m.S...)
	out = append(out, r.S...)
	out = append(out, 1000)
	for _, k := range n.Kids {
		out = append(out, k.N)
	}
	for _, k := range m.Kids {
		out = append(out, k.N)
	}
	for _, k := range l.Kids {
		out = append(out, k.N)
	}
	out = append(out, len(r.Kids))
	return out
}
