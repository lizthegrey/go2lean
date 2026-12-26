// Package sysresultreject has named results that are pointers to a lock or a
// wait group. In Go they start as nil, and a call of their methods panics. The
// model has no such nil pointer: the result would be the first primitive of the
// program (issue #1128).
package sysresultreject

import (
	"sync"

	"github.com/kitproj/go2lean/internal/translate/testdata/sysresultreject/lib"
)

func mutex() (m *sync.Mutex) { return }

func rwmutex() (m *sync.RWMutex) { return }

func group() (wg *sync.WaitGroup) { return }

func blank() (_ *sync.Mutex) { return }

func alias() (m lib.M) { return }

func second(n int) (k int, m *sync.Mutex) { return }

func pick(first bool, a *sync.Mutex) (m *sync.Mutex) {
	if first {
		m = a
	}
	return
}

// This one is right in Go, but the check does not look at the assignments.
func always(a *sync.Mutex) (m *sync.Mutex) {
	m = a
	return
}

// A result with no name has a value at each return.
func unnamed(a *sync.Mutex) *sync.Mutex { return a }

//lean:system
func Run() {
	m := mutex()
	m.Lock()
	r := rwmutex()
	r.RLock()
	g := group()
	g.Wait()
	b := blank()
	b.Lock()
	l := alias()
	l.Lock()
	_, s := second(1)
	s.Lock()
	var mu sync.Mutex
	p := pick(false, &mu)
	p.Lock()
	a := always(&mu)
	a.Lock()
	u := unnamed(&mu)
	u.Lock()
}
