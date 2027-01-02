// Package input has struct literals whose values Go computes in the order of
// the source, and not in the order of the fields (issue #1225).
package input

import (
	"sync"
	"sync/atomic"
)

type value struct{ a, b int64 }

type part struct {
	mu   sync.Mutex
	x, y int64
}

type whole struct {
	first int64
	in    part
	last  int64
}

//lean:system
func Values() {
	var n atomic.Int64
	keyed := value{b: n.Add(1), a: n.Add(2)}
	listed := value{n.Add(3), n.Add(4)}
	_, _ = keyed.a, listed.a
}

//lean:system
func Shared() {
	var n atomic.Int64
	w := &whole{last: n.Add(1), in: part{y: n.Add(2), x: n.Add(3)}, first: n.Add(4)}
	w.in.mu.Lock()
	w.in.mu.Unlock()
}

type holder struct {
	ch chan int
	xs []int
}

// The nil of a field is the nil of its type.
//
//lean:system
func NilFields() {
	var wg sync.WaitGroup
	w := &holder{xs: nil, ch: nil}
	wg.Add(1)
	go func() {
		defer wg.Done()
		if w.ch != nil || len(w.xs) != 0 {
			panic("not nil")
		}
	}()
	wg.Wait()
}
