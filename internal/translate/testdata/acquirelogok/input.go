// Package acquirelogok logs to a writer whose mutex guards the writer itself (issue #1640).
package acquirelogok

import (
	"log"
	"os"
	"sync"
)

type writer struct{ mu sync.Mutex }

func (w *writer) Write(b []byte) (int, error) {
	w.mu.Lock()
	defer w.mu.Unlock()
	return os.Stderr.Write(b)
}

func init() { log.SetOutput(&writer{}) }

var mu sync.Mutex

// Wait acquires a mutex, and nothing registers it.
func Wait() {
	mu.Lock()
	mu.Unlock()
}

// G is shared.
type G struct{ N int }

//lean:may_panic
//lean:requires g != nil
//lean:ensures r
func Same(g *G) (r bool) {
	x := g.N
	log.Print("a")
	return x == g.N
}
