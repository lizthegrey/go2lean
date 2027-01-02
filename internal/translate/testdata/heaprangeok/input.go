// Package heaprangeok has range loops over a slice or a map of a //lean:heap node that stay
// accepted (issue #1754): the body writes nothing that the loop reads later.
package heaprangeok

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

func set(p *Node, v int) {
	if p != nil && len(p.S) > 1 {
		p.S[1] = v
	}
}

// Defer writes the slice after the loop.
func Defer(p *Node) int {
	r := 0
	for _, x := range p.S {
		defer set(p, 9)
		r += x
	}
	return r
}

// Trusted has no loop in the model.
//
//lean:trusted
//lean:ensures true
func Trusted(p, q *Node) {
	for _, x := range p.S {
		q.S[1] = x
	}
}

// Deep calls itself in the loop, and writes another field.
//
//lean:requires d >= 0
//lean:decreases d
func Deep(p *Node, d int) {
	if p == nil || d == 0 {
		return
	}
	for _, k := range p.Kids {
		Deep(k, d-1)
	}
	p.N++
}
