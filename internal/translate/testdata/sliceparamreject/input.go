// Package sliceparamreject has slice and map parameters with the memory of a
// field that the function, or a function that it calls, also writes. Each one is
// an error.
package sliceparamreject

import "unsafe"

type R struct {
	n  int
	in []byte
}

func (r *R) close() { r.n = 0 }

type T struct{ n int }

func (t *T) set() { t.n = 9 }

type S struct {
	dict, out []byte
	n         int
	br        *R
	items     []T
	m         map[int]int
}

func use(b []byte) int {
	if len(b) > 0 {
		return int(b[0])
	}
	return -1
}

func (s *S) hit() {
	if len(s.dict) > 0 {
		s.dict[0] = 9
	}
}

//lean:ensures true
func (s *S) Write(h []byte) int {
	h = s.dict
	s.dict[0] = 9
	return use(h)
}

//lean:ensures true
func (s *S) Through(h []byte) int {
	h = s.dict
	h[0] = 9
	return use(s.dict)
}

//lean:ensures true
func (s *S) Local(h []byte) int {
	h = s.dict
	b := h
	b[0] = 9
	return use(s.dict)
}

//lean:ensures true
func (s *S) Call(h []byte) int {
	h = s.dict
	s.hit()
	return use(h)
}

//lean:ensures true
func (s *S) Append(h []byte) int {
	h = s.dict[:1]
	h = append(h, 9)
	return int(s.dict[1])
}

//lean:ensures true
func (s *S) Store(h []byte) {
	h = s.dict
	s.out = h
}

//lean:ensures true
func (s *S) Map(h map[int]int) int {
	h = s.m
	s.m[1] = 9
	return h[1]
}

//lean:ensures true
func Params(h, q []byte) int {
	h = q
	q[0] = 9
	return use(h)
}

// Item calls a method that writes a field of an element of the slice.
//
//lean:ensures true
func (s *S) Item() int {
	x := s.items
	s.items[0].set()
	return x[0].n
}

// Range calls a method that writes a field of an element, in a range over the
// slice: in Go v is 9 in the second round.
//
//lean:requires s != nil && len(s.items) == 2
//lean:ensures true
func (s *S) Range() int {
	sum := 0
	for _, v := range s.items {
		s.items[1].set()
		sum += v.n
	}
	return sum
}

// RangePointer does it through a pointer to the element.
//
//lean:requires s != nil && len(s.items) == 2
//lean:ensures true
func (s *S) RangePointer() int {
	sum := 0
	for _, v := range s.items {
		p := &s.items[1]
		p.set()
		sum += v.n
	}
	return sum
}

func setT(t *T) { t.n = 9 }

// RangeArgument gives the element to a function.
//
//lean:requires s != nil && len(s.items) == 2
//lean:ensures true
func (s *S) RangeArgument() int {
	sum := 0
	for _, v := range s.items {
		setT(&s.items[1])
		sum += v.n
	}
	return sum
}

// Number gives a slice with the field n as its element.
//
//lean:trusted
func (r *R) Number() []int { return unsafe.Slice(&r.n, 1) }

// Pointed gives a slice with the field that the pointer in an element points to.
//
//lean:trusted
func (r *R) Pointed() []int { return unsafe.Slice(*unsafe.SliceData([]*int{&r.n}), 1) }

type held struct{ p *int }

func (h *held) get() *int { return h.p }

// Held gets that pointer from a method of the element.
//
//lean:trusted
func (r *R) Held() []int {
	h := []held{{&r.n}}
	return unsafe.Slice((&h[0]).get(), 1)
}
