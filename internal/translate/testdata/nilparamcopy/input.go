// Package nilparamcopy has a parameter that the function sets to nil, and a copy of
// it (issue #1624).
package nilparamcopy

type Node struct {
	v    int
	next *Node
}

// The caller gets the memory back that the parameter had before p = nil, so a write
// through another name for it after that is an error (issue #1624).

//lean:ensures true
func CopyWrites(p *int) int {
	*p = 1
	q := p
	p = nil
	*q = 2
	return 0
}

//lean:ensures true
func CopySwap(p *Node) {
	p.v = 1
	var q *Node
	p, q = nil, p.next
	q.v = 2
}

func set(p *Node) { p.v = 2 }

//lean:ensures true
func CopyCall(p *Node) {
	p.v = 1
	q := p
	p = nil
	set(q)
}

func give(p *Node) *Node {
	p.v = 1
	q := p
	p = nil
	return q
}

// CopyResult: the function gives the copy back, and its caller writes it.
//
//lean:ensures true
func CopyResult() int {
	n := &Node{}
	r := give(n)
	r.v = 9
	return n.v
}

// CopyReads is accepted: nothing writes after p = nil.
//
//lean:ensures true
func CopyReads(p *Node) int {
	p.v = 1
	q := p
	p = nil
	return q.v
}

// CopyDefines is the same with :=, where only q is new.
//
//lean:ensures true
func CopyDefines(p *Node) int {
	p.v = 1
	p, q := nil, p
	return q.v
}
