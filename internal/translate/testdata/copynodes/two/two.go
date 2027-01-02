// Package two uses the nodes of lib itself and through q, so it has a copy of both. F(o, o.L) is not 0
// in Go, and the model has the two lists in one store.
package two

import (
	"example.com/copynodes/lib"
	"example.com/copynodes/q"
)

//lean:may_panic
//lean:ensures r == 0
func F(o q.Open, l *lib.List) (r int) {
	n := l.Len()
	q.Use(o)
	return l.Len() - n
}

//lean:may_panic
func G(a int) int {
	l := lib.New()
	o := q.Open{L: l}
	if a > 3 {
		o = q.Mk()
	}
	return F(o, l)
}
