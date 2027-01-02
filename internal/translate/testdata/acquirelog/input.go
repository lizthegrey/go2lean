// Package acquirelog logs to a writer that lets go of a mutex and takes it again: another
// goroutine can change the memory of a parameter during the call (issue #1640).
package acquirelog

import (
	"io"
	"log"
	"sync"
)

var mu sync.Mutex

func pause() {
	mu.Unlock()
	mu.Lock()
}

type writer struct{}

func (writer) Write(b []byte) (int, error) { pause(); return len(b), nil }

func init() { log.SetOutput(io.MultiWriter(io.Discard, writer{})) }

// G is shared.
type G struct{ N int }

// Same is false if another goroutine changes g while it has the mutex.
//
//lean:may_panic
//lean:requires g != nil
//lean:ensures r
func Same(g *G) (r bool) {
	x := g.N
	log.Print("a")
	return x == g.N
}

func say() { log.Print("a") }

// Helper logs in another function.
//
//lean:may_panic
//lean:requires g != nil
//lean:ensures r
func Helper(g *G) (r bool) {
	x := g.N
	say()
	return x == g.N
}

// Count is no error: an int is not shared.
//
//lean:may_panic
//lean:ensures r == n
func Count(n int) (r int) {
	log.Print("a")
	return n
}
