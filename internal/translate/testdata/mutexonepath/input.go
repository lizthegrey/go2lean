// Package mutexonepath has uses of a mutex that are right in Go on each path,
// next to the misuses of mutexonepathreject (issue #972).
package mutexonepath

import (
	"log"
	"sync"
)

var (
	mu sync.Mutex
	rw sync.RWMutex
)

type S struct {
	mu sync.Mutex
	n  int
}

func LockAndDefer(a bool) int {
	if a {
		mu.Lock()
		defer mu.Unlock()
	}
	return 1
}

// Release and Relock are right for a caller that holds mu.
func Release(a bool) {
	if a {
		mu.Unlock()
	}
}

func Relock() {
	mu.Unlock()
	mu.Lock()
}

func ReadRelock() {
	rw.RUnlock()
	rw.RLock()
}

func Loop(n int) {
	mu.Lock()
	for i := range n {
		mu.Unlock()
		if i == 3 {
			mu.Lock()
			continue
		}
		mu.Lock()
		if i == 5 {
			break
		}
	}
	mu.Unlock()
}

func Reads(n int) {
	for range n {
		rw.RLock()
		rw.RUnlock()
	}
	rw.Lock()
	rw.Unlock()
}

func Each(xs []S) {
	for i := range xs {
		xs[i].mu.Lock()
		xs[i].n++
		xs[i].mu.Unlock()
	}
}

func Goto(a int) {
	mu.Lock()
	if a > 0 {
		goto done
	}
	a++
done:
	mu.Unlock()
}

func Panic(a int) int {
	mu.Lock()
	if a > 0 {
		mu.Unlock()
		panic("a")
	}
	if a < -5 {
		mu.Unlock()
		log.Fatal("a")
	}
	defer mu.Unlock()
	return a
}

func Local(a int) int {
	var s S
	s.mu.Lock()
	s.n = a
	s.mu.Unlock()
	s = S{n: a}
	s.mu.Lock()
	return s.n
}

func Elements(i int) int {
	var a [4]sync.Mutex
	a[i&3].Lock()
	a[i&3].Unlock()
	a[0].Lock()
	a[1].Lock()
	return 1
}

func NewEachTime(n int) int {
	t := 0
	for i := range n {
		s := S{n: i}
		s.mu.Lock()
		t += s.n
	}
	return t
}

type P struct {
	s *S
	n int
}

// The caller can hold s.mu.
func Behind(s *S) {
	p := P{s: s}
	p.s.mu.Unlock()
}

func lockFirst(ms []sync.Mutex) { ms[0].Lock() }

func Slice() {
	var a [2]sync.Mutex
	lockFirst(a[:])
	a[0].Unlock()
}
