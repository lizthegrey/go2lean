// Package q has a copy of the nodes of lib.
package q

import "example.com/copynodes/lib"

type H struct {
	l *lib.List
	N int
}

//lean:may_panic
func New() H { return H{l: lib.New()} }

//lean:may_panic
func (h H) Add(v int) int { n := h.l.Push(v); lib.Bump(); return n.V + h.l.Len() }

//lean:may_panic
func (h H) First(v int) *lib.Node { return h.l.Push(v) }

type Open struct{ L *lib.List }

//lean:may_panic
func Mk() Open { return Open{lib.New()} }

//lean:may_panic
func Use(o Open) int { o.L.Push(1); return o.L.Len() }

//lean:may_panic
func Ops(a, b int) (int, int) {
	h, k := New(), New()
	h.Add(a)
	x := h.First(b)
	x.V++
	return h.Add(x.V), k.Add(b) + lib.Bump()
}

//lean:may_panic
func Nil(a int) int { return H{}.Add(a) }
