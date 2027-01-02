// Package far has another //lean:heap type with the fields of plain.B, and imports a package
// with the conversion (issue #1730).
package far

import (
	"example.com/heapconvertdep/mid"
	"example.com/heapconvertdep/plain"
)

//lean:heap
type a struct{ N int }

//lean:requires p != nil
//lean:ensures r == 1
func f(p *a) (r int) {
	p.N = 1
	return p.N
}

func F() int {
	x := &a{}
	mid.Conv((*plain.Plain)(x)).N = 2
	return f(x)
}
