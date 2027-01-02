// Package q2 has a copy of the nodes of lib, as q has.
package q2

import "example.com/copynodes/lib"

type H struct{ L *lib.List }

//lean:may_panic
func (h H) Len() int { return h.L.Len() }
