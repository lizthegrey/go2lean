// Package farpart has no conversion, and the place is a part of a node (issue #1730).
package farpart

import (
	"example.com/heapconvertdep/mid"
	"example.com/heapconvertdep/plain"
)

//lean:heap
type a struct {
	in plain.Plain
	k  int
}

//lean:requires p != nil
//lean:ensures r == 1
func f(p *a) (r int) {
	p.in.N = 1
	return p.in.N
}

func F() int {
	x := &a{}
	mid.Conv(&x.in).N = 2
	return f(x)
}
