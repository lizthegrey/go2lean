// Package register logs to a writer that another package registers (issue #1399).
package register

import (
	"log"

	"example.com/fmtcross/depregister"
)

// F gives the length of the line in Go.
//
//lean:may_panic
//lean:requires t != nil
//lean:ensures r == 0
func F(t *depregister.Tail) (r int) {
	t.N = 0
	log.Print("a")
	return t.N
}
