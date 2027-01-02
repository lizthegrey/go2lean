// Package registerown logs to its own writer, which another package registers (issue #1399).
package registerown

import (
	"log"

	"example.com/fmtcross/depregister"
)

type tail struct{ n int }

func (t *tail) Write(b []byte) (int, error) { t.n = len(b); return len(b), nil }

// Setup logs to t.
func Setup(t *tail) { depregister.Set(t) }

// F gives the length of the line in Go.
//
//lean:may_panic
//lean:requires t != nil
//lean:ensures r == 0
func F(t *tail) (r int) {
	t.n = 0
	log.Print("a")
	return t.n
}
