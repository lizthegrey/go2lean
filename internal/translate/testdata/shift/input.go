// Package shift moves the elements of a slice whose elements hold memory (#1566).
package shift

type N struct{ k int }

type E struct {
	l byte
	n *N
}

type T struct {
	es []E
	ps []*N
}

// Del is a delete.
func (t *T) Del(i int) {
	copy(t.es[i:], t.es[i+1:])
	t.es[len(t.es)-1] = E{}
	t.es = t.es[:len(t.es)-1]
}

// Put is an insert.
func (t *T) Put(i int, n *N) {
	copy(t.ps[i+1:], t.ps[i:])
	t.ps[i] = n
}

// First deletes the first element: the slice itself is the part from 0.
func (t *T) First() {
	copy(t.ps, t.ps[1:])
	t.ps[len(t.ps)-1] = nil
}

// Take gives the element back.
func (t *T) Take(i int) *N {
	n := t.ps[i]
	copy(t.ps[i:], t.ps[i+1:])
	t.ps[len(t.ps)-1] = nil
	return n
}

type items[A any] []A

func (s *items[A]) insertAt(index int, item A) {
	var zero A
	*s = append(*s, zero)
	if index < len(*s) {
		copy((*s)[index+1:], (*s)[index:])
	}
	(*s)[index] = item
}

func (s *items[A]) removeAt(index int) A {
	item := (*s)[index]
	copy((*s)[index:], (*s)[index+1:])
	var zero A
	(*s)[len(*s)-1] = zero
	*s = (*s)[:len(*s)-1]
	return item
}
