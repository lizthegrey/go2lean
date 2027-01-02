// Package two would have a copy of the nodes of lib, and q has one: F(o, o.L) is 2 in Go.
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
