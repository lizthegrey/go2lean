// Package heaprangereject has range loops over a slice or a map of a //lean:heap node whose
// body writes what the loop reads (issue #1754).
package heaprangereject

//lean:heap
type Node struct {
	N    int
	S    []int
	M    map[int]int
	Kids []*Node
}

//lean:requires p != nil && len(p.S) > 1
func set(p *Node, v int) { p.S[1] = v }

func deep(p *Node, v int) int {
	if p != nil && len(p.S) > 1 {
		set(p, v)
	}
	return v
}

//lean:ensures true
func Call(p *Node) int {
	r := 0
	for _, x := range p.S {
		r = deep(p, 2) + x
	}
	return r
}

//lean:ensures true
func Name(p, q *Node) int {
	r := 0
	for _, x := range p.S {
		q.S[1] = 2
		r += x
	}
	return r
}

//lean:ensures true
func Index(p, q *Node) int {
	r := 0
	for i, x := range p.S {
		q.S[i]++
		r += x
	}
	return r
}

// Moved gives the node another slice, so p.S[i] can be another element.
//
//lean:ensures true
func Moved(p *Node) int {
	r := 0
	for i, x := range p.S {
		p.S = append(p.S, x)
		p.S[i] = 3
		r += x
	}
	return r
}

//lean:ensures true
func Map(p, q *Node) int {
	r := 0
	for k := range p.M {
		q.M[k+1] = 1
		r++
	}
	return r
}

//lean:ensures true
func Delete(p, q *Node) int {
	r := 0
	for k := range p.M {
		delete(q.M, k+1)
		r++
	}
	return r
}

// Walk changes the slice of the kid, which can be the node itself.
//
//lean:ensures true
func Walk(p *Node) {
	for _, k := range p.Kids {
		if k != nil && len(k.Kids) > 0 {
			k.Kids[0] = nil
		}
	}
}

//lean:trusted
//lean:ensures true
func trusted(p *Node) { p.S[0] = 1 }

//lean:ensures true
func Trusted(p, q *Node) int {
	r := 0
	for _, x := range p.S {
		trusted(q)
		r += x
	}
	return r
}

// Shrink gives the node a part of its slice, so the append writes the memory of the loop.
//
//lean:ensures true
func Shrink(p, q *Node) int {
	r := 0
	for i, x := range p.S {
		if i == 0 {
			q.S = q.S[1:]
		}
		q.S = append(q.S, 9)
		r += x
	}
	return r
}

// Deep calls itself in the loop, and writes the kids of a node.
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
	if len(p.Kids) > 0 {
		p.Kids[0] = nil
	}
}

// Operand has a call in the operand of a deferred call, which runs in the loop.
//
//lean:ensures true
func Operand(p *Node) int {
	r := 0
	for _, x := range p.S {
		defer count(deep(p, 2))
		r += x
	}
	return r
}

func count(int) {}
