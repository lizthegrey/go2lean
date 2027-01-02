// Package heapslice has the uses of a slice of a //lean:heap node that give nothing else its
// memory (issue #1566), as the nodes of a B-tree need them.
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
