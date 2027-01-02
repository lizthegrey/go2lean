// Package ifacepointerreject has methods that a call through an interface can run, and callers that
// write memory with two names after a call of a method with a pointer receiver (issue #1566).
package ifacepointerreject

import "container/heap"

type T struct{ x int }

type Bag interface {
	Put(l *List, t *T)
	Pair() (*T, *T)
}

type List struct{ es []*T }

// A struct: a call through Bag runs its methods, and the caller does not know which one.

type Val struct{ n int }

func (v Val) Put(l *List, t *T) { l.es = append(l.es, t) }

func (v Val) Pair() (*T, *T) {
	t := &T{x: v.n}
	return t, t
}

func Call(b Bag, l *List, t *T) int {
	b.Put(l, t)
	t.x = 9
	return l.es[0].x
}

func Both(b Bag) int {
	p, q := b.Pair()
	p.x = 9
	return q.x
}

// A pointer: the callers see what the method shares.

type Ptr struct{ n int }

func (v *Ptr) Put(l *List, t *T) { l.es = append(l.es, t) }

func (v *Ptr) Pair() (*T, *T) {
	t := &T{x: v.n}
	return t, t
}

func CallPtr(v *Ptr, l *List, t *T) int {
	v.Put(l, t)
	t.x = 9
	return l.es[0].x
}

func BothPtr(v *Ptr) int {
	p, q := v.Pair()
	p.x = 9
	return q.x
}

// A struct that embeds the pointer has its methods.

type Inner struct{ n int }

func (i *Inner) Twins() (*T, *T) {
	t := &T{x: i.n}
	return t, t
}

type Outer struct{ *Inner }

type Twin interface{ Twins() (*T, *T) }

func Embedded(w Twin) int {
	p, q := w.Twins()
	p.x = 9
	return q.x
}

// A pointer as the interface has no model.

func Conv(l *List, t *T) {
	var b Bag = &Ptr{}
	b.Put(l, t)
}

// An interface in a function.

type Loc struct{ n int }

func (l Loc) Halves() (*T, *T) {
	t := &T{x: l.n}
	return t, t
}

func Local(n int) int {
	type halver interface{ Halves() (*T, *T) }
	var h halver = Loc{n}
	p, q := h.Halves()
	p.x = 9
	return q.x
}

// An interface with no name, and a method value.

func NoName(b interface{ Pair() (*T, *T) }) int {
	p, q := b.Pair()
	p.x = 9
	return q.x
}

func Value(v *Ptr) int {
	f := v.Pair
	p, q := f()
	p.x = 9
	return q.x
}

// For an interface of the standard library, a generic one and an alias, the name decides, as they
// have no model.

type Heap struct{ es []any }

func (h *Heap) Len() int           { return len(h.es) }
func (h *Heap) Less(i, j int) bool { return i < j }
func (h *Heap) Swap(i, j int)      {}
func (h *Heap) Push(x any)         { h.es = append(h.es, x) }
func (h *Heap) Pop() any           { return nil }

var _ heap.Interface = (*Heap)(nil)

type Gen[X any] interface{ Thirds() (*T, *X) }

type Third struct{ n int }

func (v *Third) Thirds() (*T, *T) {
	t := &T{x: v.n}
	return t, t
}

type Alias = interface{ Quarters() (*T, *T) }

type Quarter struct{ n int }

func (v *Quarter) Quarters() (*T, *T) {
	t := &T{x: v.n}
	return t, t
}
