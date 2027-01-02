// Package shift has functions that move the elements of a slice whose elements hold
// memory (#1566): a delete and an insert, and writes through the elements after them.
package shift

type N struct{ k int }

type E struct {
	l int
	n *N
}

type T struct {
	ps []*N
	es []E
	rs [][]int
}

func build(xs []int) *T {
	t := &T{}
	for i, x := range xs {
		t.ps = append(t.ps, &N{k: x})
		t.es = append(t.es, E{l: i, n: &N{k: x + 1}})
		t.rs = append(t.rs, []int{x, i})
	}
	return t
}

func (t *T) sum() int {
	n := 0
	for i := range t.ps {
		n = n * 3
		if t.ps[i] != nil {
			n += t.ps[i].k
		}
		if t.es[i].n != nil {
			n += t.es[i].n.k*5 + t.es[i].l
		}
		if len(t.rs[i]) > 0 {
			n += t.rs[i][0]*7 + t.rs[i][1]
		}
	}
	return n
}

func (t *T) del(i int) {
	copy(t.ps[i:], t.ps[i+1:])
	t.ps[len(t.ps)-1] = nil
	copy(t.es[i:], t.es[i+1:])
	t.es[len(t.es)-1] = E{}
	copy(t.rs[i:], t.rs[i+1:])
	t.rs[len(t.rs)-1] = nil
}

func (t *T) put(i int, k int) {
	copy(t.ps[i+1:], t.ps[i:])
	t.ps[i] = &N{k: k}
	if i > 1 {
		copy(t.es[i:], t.es[i-1:])
	}
	t.es[i-1] = E{l: k, n: nil}
	copy(t.rs[1:], t.rs)
	t.rs[0] = []int{k, i}
}

func small(i int) int { return (i%6 + 6) % 6 }

// Del writes an element after the delete.
func Del(xs []int, i, j, d int) int {
	t := build(xs)
	i, j = small(i)-1, small(j)
	t.del(i)
	t.ps[j].k += d
	t.es[j].n.k -= d
	t.rs[j][0] *= 2
	return t.sum()
}

// Put writes an element after the insert.
func Put(xs []int, i, j, d int) int {
	t := build(xs)
	i, j = small(i), small(j)
	t.put(i, d)
	t.ps[j].k += d
	t.rs[j][0] += 3
	return t.sum()
}

// Both moves two times.
func Both(xs []int, i, j, d int) int {
	t := build(xs)
	i, j = small(i), small(j)
	t.put(j, d)
	t.del(i)
	t.ps[0].k++
	return t.sum()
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

// Items inserts and removes values.
func Items(xs []int, i, j, d int) int {
	var s items[int]
	for _, x := range xs {
		s.insertAt(0, x)
	}
	s.insertAt(small(i), d)
	n := s.removeAt(small(j))
	for _, x := range s {
		n = n*3 + x
	}
	return n
}

// Nodes inserts pointers.
func Nodes(xs []int, i, d int) int {
	var s items[*N]
	for _, x := range xs {
		s.insertAt(len(s), &N{k: x})
	}
	s.insertAt(small(i), &N{k: d})
	n := 0
	for _, y := range s {
		n = n*3 + y.k
	}
	return n
}

// Name reads an element through a name of the slice, which sees the move.
func Name(a, b, c, d int) int {
	s := []*N{&N{k: a}, &N{k: b}, &N{k: c}}
	w := s[1:]
	copy(s[0:], s[1:])
	s[len(s)-1] = &N{k: 1}
	s[1].k += d
	return w[0].k*3 + s[0].k
}

// Kept reads an element that the delete moved.
func Kept(xs []int, i, d int) int {
	t := build(xs)
	i = small(i)
	x := t.ps[1]
	copy(t.ps[i:], t.ps[i+1:])
	t.ps[len(t.ps)-1] = nil
	n := x.k*13 + d
	return n + t.sum()
}
