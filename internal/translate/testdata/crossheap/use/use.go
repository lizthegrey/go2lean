// Package use calls methods of another package that use its state (issue #1566).
package use

import "example.com/crossheap/lib"

var mine int

type Stack struct{ l *lib.List }

func New() *Stack { return &Stack{l: lib.New()} }

func (s *Stack) Push(v int) { s.l.Add(v); mine++ }

// Two has the last value.
//
//lean:may_panic
func Two() int {
	s := New()
	s.Push(4)
	s.Push(5)
	return s.l.First()
}

// Shared reads through a what it writes through b: they have the same nodes.
//
//lean:requires a != nil
//lean:ensures result == 7
func Shared(a *lib.List) int {
	a.Add(1)
	b := *a
	b.SetFirst(7)
	return a.First()
}

// Loop writes the state of lib at each pass, and not that of this package.
//
//lean:may_panic
func Loop(l *lib.List, n int) int {
	mine = 1
	i := 0
	//lean:decreases n - i
	for i < n {
		l.SetFirst(i)
		i++
	}
	//lean:decreases n - i
	for i < n+3 {
		i++
	}
	return mine + lib.Total()
}

// Args writes a part of a slice, a map and an array.
//
//lean:may_panic
func Args(xs []int, p *[3]int, m map[string]int) int {
	lib.Write(xs[1:], m)
	lib.Write(p[:], m)
	return xs[1] + p[0] + m["a"]
}

// Own writes the state of this package at each pass, and not that of lib.
//
//lean:may_panic
func Own(l *lib.List, n int) int {
	l.SetFirst(1)
	i := 0
	//lean:decreases n - i
	for i < n {
		mine++
		i++
	}
	return l.First()
}

// Trusted writes the state of lib: its axiom must not say that it stays the same.
//
//lean:trusted
//lean:ensures true
func Trusted() int { lib.Inc(); return lib.Total() }
