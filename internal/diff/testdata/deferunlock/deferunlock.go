// Package deferunlock defers a method of a mutex behind a nil pointer. Go needs the mutex only
// when the call runs, so an exit before it ends the program (issue #1862).
package deferunlock

import (
	"os"
	"sync"
)

type B struct {
	mu sync.Mutex
	p  *sync.Mutex
}

func Mutex() {
	var m *sync.Mutex
	defer m.Unlock()
	os.Exit(7)
}

func RWMutex() {
	var m *sync.RWMutex
	defer m.RUnlock()
	os.Exit(7)
}

func Field() {
	var b B
	defer b.p.Unlock()
	os.Exit(7)
}

func Element(n int) {
	s := []*sync.Mutex{nil}
	defer s[n].Unlock()
	os.Exit(7)
}

func Nested(c bool) {
	var m *sync.Mutex
	if c {
		defer m.Unlock()
	}
	os.Exit(7)
}

// NilStruct panics at the defer: Go needs the address of the field there.
func NilStruct() {
	var b *B
	defer b.mu.Unlock()
	os.Exit(7)
}

// Star panics at the defer, where Go reads through the pointer.
func Star() {
	var m *sync.Mutex
	defer (*m).Unlock()
	os.Exit(7)
}
