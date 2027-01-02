// Package heapconvertgenericok converts a pointer to a node of a generic //lean:heap type in
// code that go2lean leaves out, and the node stays in one store (issue #1730).
package heapconvertgenericok

//lean:heap
type node[T any] struct {
	value T
	next  *node[T]
}

// These have other fields than node: other names, and fewer fields.
//
//lean:heap
type owner[T any] struct{ first, last *node[T] }

//lean:heap
type cell[T any] struct{ value *node[T] }

// List is another name for one instance, as FreeList of google/btree is.
type List node[int]

func set[T any](n *node[T], v T) {
	if n != nil {
		n.value = v
	}
}

func own[T any](o *owner[T], n *node[T]) {
	if o != nil {
		o.first = n
	}
}

func put[T any](c *cell[T], v *node[T]) {
	if c != nil {
		c.value = v
	}
}

//lean:ensures true
func f(p *node[int], q *node[int64], o *owner[int], c *cell[int]) {
	set(p, 1)
	set(q, 2)
	own(o, p)
	put(c, p)
}

func (l *List) F(ch chan int) {
	<-ch
	f((*node[int])(l), nil, nil, nil)
}

type wrap[T any] struct{ n int }

// No field holds a T, and two instances have other fields all the same.
//
//lean:heap
type held[T any] struct {
	w    wrap[T]
	next *held[T]
}

type Held held[int]

// other has the names of fixed, and a field of another type in each instance.
//
//lean:heap
type other[T any] struct {
	s string
	t T
}

//lean:heap
type fixed struct {
	s int
	t int
}

type Fixed fixed

func length[T any](p *held[T]) int {
	if p == nil {
		return 0
	}
	return p.w.n
}

func text[T any](p *other[T]) string {
	if p == nil {
		return ""
	}
	return p.s
}

//lean:ensures true
func g(p *held[int], q *fixed, o *other[int]) int {
	if q != nil {
		q.s = len(text(o))
	}
	return length(p)
}

func (h *Held) G(q *Fixed, ch chan int) int {
	<-ch
	return g((*held[int])(h), (*fixed)(q), nil)
}
