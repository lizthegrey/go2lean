// Package use calls methods of lib that use its state, and compares with Go (TestCrossHeap).
package use

import "github.com/kitproj/go2lean/internal/diff/testdata/crossheap/lib"

var mine int

type stack struct{ l *lib.List }

func (s *stack) push(v int8) { s.l.Add(v); mine++ }

//lean:may_panic
func Stack(a, b, c int8, k uint8) (int8, int8, int, int) {
	lib.Reset()
	mine = 0
	s := &stack{l: lib.New()}
	s.push(a)
	s.push(b)
	if k%2 == 0 {
		s.push(c)
	}
	x := s.l.Pop()
	if k%4 == 1 {
		s.l.Pop()
	}
	y := s.l.Pop() // panics for k%4 == 1
	return x, y, s.l.Len(), lib.Total()*10 + mine
}

// Shared has two lists with the same nodes, until one gets a new one.
//
//lean:may_panic
func Shared(a, b, c int8) (int8, int8, int8, int, int) {
	l := lib.New()
	l.Add(a)
	m := *l
	m.SetFirst(b)
	x := l.First()
	m.Add(c)
	l.SetFirst(x + 1)
	y := m.Pop()
	return x, y, m.First(), l.Len(), m.Len()
}

//lean:may_panic
func Loop(a int8, k uint8) (int8, int) {
	lib.Reset()
	l := lib.New()
	n := int(k % 5)
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		l.Add(a)
		l.SetFirst(l.First() + int8(i))
	}
	return l.First(), lib.Total() // panics for n == 0
}

//lean:may_panic
func Args(xs []int8, p [3]int8, m map[string]int) (int8, int8, int) {
	lib.Reset()
	q := p
	lib.Write(q[1:], m)
	lib.Write(xs, m)
	lib.Write(xs, m)
	return xs[0], q[1], m["a"]
}
