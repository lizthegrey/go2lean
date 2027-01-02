// Package both calls two packages that each have a copy: the two arguments can have one list.
package both

import (
	"example.com/copynodes/q"
	"example.com/copynodes/q2"
)

//lean:may_panic
//lean:ensures r == 0
func F(o q.Open, h q2.H) (r int) {
	n := h.Len()
	q.Use(o)
	return h.Len() - n
}
