// Package p calls q, whose structs have nodes of lib in them.
package p

import "example.com/copynodes/q"

//lean:may_panic
func A() int {
	h := q.New()
	h.Add(1)
	return h.Add(3)
}

//lean:may_panic
func B() int {
	o := q.Mk()
	q.Use(o)
	return q.Use(o)
}
