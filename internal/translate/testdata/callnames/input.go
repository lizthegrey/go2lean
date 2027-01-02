// Package callnames has calls that get two names for one node and write a field
// through one of them (issue #1581). In Go the call reads the write through the
// other name, so it is an error, also if the caller reads neither name again.
package callnames

type Node struct {
	v    int
	next *Node
}

type Pair struct{ a, b *Node }

func two() (*Node, *Node) {
	n := &Node{v: 1}
	return n, n
}

func pair() Pair {
	n := &Node{v: 1}
	return Pair{n, n}
}

func different() (*Node, *Node) { return &Node{v: 1}, &Node{v: 2} }

func write(p, a *Node) int {
	p.v = 7
	return a.v
}

func (n *Node) set(a *Node) int {
	n.v++
	return a.v
}

func Results() int {
	a, b := two()
	x := write(a, b)
	return x
}

func Fields() int {
	p := pair()
	x := write(p.a, p.b)
	return x
}

func Method() int {
	a, b := two()
	x := a.set(b)
	return x
}

func Statement() int {
	a, b := two()
	write(a, b)
	return 0
}

// One has only one of the names in the call.
func One() int {
	a, b := two()
	x := b.v
	write(a, &Node{})
	return x
}

// Different has two nodes.
func Different() int {
	a, b := different()
	x := write(a, b)
	return x + a.v
}
