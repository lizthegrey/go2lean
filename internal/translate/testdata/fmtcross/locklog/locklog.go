// Package locklog calls the writer of the logger, which acquires a mutex: another goroutine
// can change g during the call (issues #1422 and #1556).
package locklog

import (
	"log"

	_ "example.com/fmtcross/lockinit"
)

// G is shared.
type G struct{ N int }

// Same is false if another goroutine changes g while it has the mutex.
//
//lean:may_panic
//lean:ensures r
func Same(g *G) (r bool) {
	x := g.N
	_, _ = log.Writer().Write([]byte("a"))
	return x == g.N
}
