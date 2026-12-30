// Package nilparam has functions that write through a pointer parameter and
// then set it to nil: the caller keeps what it pointed to.
package nilparam

type T struct {
	n int
	a [4]int
}

// Stop writes *p, and stops using it for a large n.
//
//lean:requires p != nil && len(*p) == 2
//lean:ensures p != nil && len(*p) == 2 && (*p)[0] == 1
//lean:ensures n > 3 ==> (*p)[1] == old((*p)[1]) && result == 0
//lean:ensures n <= 3 ==> (*p)[1] == 2 && result == n
func Stop(p *[2]int, n int) int {
	i := n
	(*p)[0] = 1
	if n > 3 {
		i, p = 0, nil
	}
	if p != nil {
		(*p)[1] = 2
	}
	return i
}

// Plain sets p to nil at its end.
//
//lean:requires p != nil
//lean:ensures p != nil && p.n == 5
func Plain(p *T) {
	p.n = 5
	p = nil
}

// Reused sets p with :=, which also declares n (issue #1458).
//
//lean:requires p != nil
//lean:ensures p != nil && p.n == 5 && result == 5
func Reused(p *T) int {
	p.n = 5
	p, n := nil, p.n
	if p != nil {
		p.n = 6
	}
	return n
}

// Twice keeps the first value.
//
//lean:requires p != nil
//lean:ensures p != nil && p.n == 5 && result
func Twice(p *T) bool {
	p.n = 5
	p = nil
	p = nil
	return p == nil
}

// Maybe takes a nil pointer too.
//
//lean:ensures (p == nil) == (old(p) == nil)
//lean:ensures p != nil ==> p.n == 1
func Maybe(p *T) {
	if p != nil {
		p.n = 1
	}
	p = nil
}

func fill(p *T, v int) int {
	if p == nil {
		return -1
	}
	p.n = v
	return v
}

// Calls gives p to a function in the assignment, and after it.
//
//lean:requires p != nil
//lean:ensures p != nil && p.n == 7 && result == -1
func Calls(p *T) int {
	fill(p, 7)
	p = nil
	return fill(p, 8)
}

// Caller sees the write of Plain from before p = nil.
//
//lean:ensures result == 5
func Caller() int {
	x := T{n: 3}
	Plain(&x)
	return x.n
}

// Loop sets p to nil in a loop.
func Loop(p *T, n int) int {
	k := 0
	for i := range n {
		if p != nil {
			p.n = i
			k++
		}
		if i == 2 {
			p = nil
		}
	}
	return k
}
