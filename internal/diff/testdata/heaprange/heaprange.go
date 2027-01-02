// Package heaprange has range loops over a slice or a map of a //lean:heap node that stay
// accepted (issue #1754): the body writes nothing that the loop reads later.
package heaprange

//lean:heap
type Node struct {
	N    int
	S, T []int
	M    map[int]int
	Kids []*Node
}

// Other writes another field of the node, and of its kids.
func Other(p, q *Node) int {
	r := 0
	for i, x := range p.S {
		q.N += x
		if i < len(q.T) {
			q.T[i] = x
		}
		bump(p)
		r += x
	}
	return r
}

func bump(p *Node) {
	if p != nil {
		p.N++
	}
}

// Pass writes the element of the pass.
func Pass(p *Node) int {
	r := 0
	for i, x := range p.S {
		p.S[i] = x + 1
		r += x
	}
	return r
}

// Both writes the element of the pass and an element of another field.
func Both(p, q *Node) int {
	r := 0
	for i, x := range p.S {
		p.S[i] = 0
		if len(q.T) > 0 {
			q.T[0] = x
		}
		r += x
	}
	return r
}

// Whole gives the nodes another slice: the loop goes on with the old one.
func Whole(p, q *Node) int {
	r := 0
	for _, x := range p.S {
		q.S = []int{x}
		r = r*10 + x
	}
	return r
}

// Grow appends to the slice: the loop has the length from before.
func Grow(p, q *Node) int {
	r := 0
	for _, x := range p.S {
		q.S = append(q.S, x)
		r++
	}
	return r
}

// Length reads no element.
func Length(p, q *Node) int {
	r := 0
	for i := range p.S {
		q.S[0] = i
		r++
	}
	return r
}

// Kids writes a field of each kid.
func Kids(p *Node) {
	for _, k := range p.Kids {
		if k != nil {
			k.N = len(k.Kids)
			k.S = append(k.S, 1)
		}
	}
}

// Run calls the loops with two names of one node (same), and with two nodes.
func Run(a, b, c int, same bool) []int {
	p := &Node{S: []int{a, b, c}, T: []int{1, 2, 3}}
	q := &Node{S: []int{c, a}, T: []int{4, 5, 6, 7}}
	p.Kids = []*Node{q, p, nil}
	if same {
		q = p
	}
	var out []int
	r := Other(p, q)
	out = append(out, r, p.N, q.N)
	r = Pass(p)
	out = append(out, r, p.S[0])
	r = Both(p, q)
	out = append(out, r, p.S[0], q.T[0])
	r = Grow(p, q)
	out = append(out, r, len(p.S), len(q.S))
	r = Length(p, q)
	out = append(out, r, q.S[0])
	Kids(p)
	out = append(out, len(p.S), q.N)
	r = Whole(p, q)
	out = append(out, r, len(p.S), len(q.S), q.S[0])
	return out
}
