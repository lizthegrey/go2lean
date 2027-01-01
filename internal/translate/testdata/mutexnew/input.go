// Package mutexnew has uses of the mutex of a new value that are right in Go,
// next to the misuses of mutexnewreject (issue #972).
package mutexnew

import "sync"

type S struct {
	mu sync.Mutex
	n  int
}

type P struct {
	s *S
	n int
}

func lock(s *S) { s.mu.Lock() }

func lockInner(p *P) { p.s.mu.Lock() }

func (s *S) lock() { s.mu.Lock() }

func Return() *S {
	s := &S{n: 1}
	s.mu.Lock()
	s.n = 2
	s.mu.Unlock()
	return s
}

// ReturnLocked gives a locked mutex to the caller.
func ReturnLocked() *S {
	s := &S{n: 1}
	s.mu.Lock()
	return s
}

func Helper() int {
	s := &S{n: 1}
	lock(s)
	s.mu.Unlock()
	return s.n
}

func Method() int {
	s := &S{n: 1}
	s.lock()
	s.mu.Unlock()
	return s.n
}

func HelperInner() int {
	p := &P{s: &S{n: 1}}
	lockInner(p)
	p.s.mu.Unlock()
	return p.n
}

func HelperInnerField() int {
	p := &P{s: &S{n: 1}}
	lock(p.s)
	p.s.mu.Unlock()
	return p.n
}

func Last(xs []S) {
	xs[len(xs)-1].mu.Lock()
	xs[len(xs)-1].n++
	xs[len(xs)-1].mu.Unlock()
}

func Grow(n int) int {
	var xs []S
	for i := range n {
		xs = append(xs, S{n: i})
		xs[i].mu.Lock()
		xs[i].n++
		xs[i].mu.Unlock()
	}
	return len(xs)
}

func Make(n int) int {
	xs := make([]S, n)
	for i := range xs {
		xs[i].mu.Lock()
		xs[i].n = i
		xs[i].mu.Unlock()
	}
	return len(xs)
}

func Nil(a bool) int {
	s := &S{n: 1}
	if s == nil {
		return 0
	}
	s.mu.Lock()
	return s.n
}

func CallThenLock(p *P) int {
	s := &S{n: 1}
	lockInner(p)
	s.mu.Lock()
	return s.n
}

func take(s *S) bool {
	s.mu.Lock()
	return true
}

func InIf() int {
	s := &S{n: 1}
	if take(s) {
		s.mu.Unlock()
	}
	return s.n
}

func InSwitch() int {
	s := &S{n: 1}
	switch take(s) {
	case true:
		s.mu.Unlock()
	}
	return s.n
}

func InAssign() int {
	s := &S{n: 1}
	ok := take(s)
	s.mu.Unlock()
	if ok {
		return 1
	}
	return s.n
}

func InVar() int {
	s := &S{n: 1}
	var ok = take(s)
	s.mu.Unlock()
	if ok {
		return 1
	}
	return s.n
}

func InReturn() bool {
	s := &S{n: 1}
	defer s.mu.Unlock()
	return take(s)
}

// Release is right for a caller that holds s.mu.
func Release(s *S) {
	ps := [1]P{{s: s}}
	ps[0].s.mu.Unlock()
}

func call(f func() int) int { return f() }

func InLiteral() int {
	var mu sync.Mutex
	n := call(func() int {
		mu.Lock()
		return 1
	})
	mu.Unlock()
	return n
}

func Delete(m map[string]S, k string) int {
	delete(m, k)
	if _, ok := m[k]; ok {
		return 1
	}
	return 0
}

type Q struct {
	xs []S
}

// UnlockOld is right for a caller that holds the mutex of the element i.
func UnlockOld(p *Q, i int) {
	p.xs = append(p.xs, S{})
	p.xs[i].mu.Unlock()
}

// Issue #1353: a mutex in an element of a literal that a caller can hold, or that the
// function locks.

func IndexOfShared(s *S) int {
	t := []*S{s}[0]
	t.mu.Unlock()
	return 1
}

func RangeOfNew() int {
	for _, t := range []*S{&S{n: 1}, &S{n: 2}} {
		t.mu.Lock()
		t.mu.Unlock()
	}
	return 1
}

func RangeBlank(xs []S) int {
	n := 0
	for i, _ := range xs {
		n = i
	}
	return n
}

func RangeValueOnly(m map[S]int) int {
	n := 0
	for _, v := range m {
		n += v
	}
	return n
}

func lockOf(s *S) { s.mu.Lock() }

// UnlockRanged is right in Go: lockOf locks the mutex, and go2lean does not see
// a lock in another function.
func UnlockRanged() int {
	for _, t := range []*S{&S{n: 1}} {
		lockOf(t)
		t.mu.Unlock()
	}
	return 1
}
