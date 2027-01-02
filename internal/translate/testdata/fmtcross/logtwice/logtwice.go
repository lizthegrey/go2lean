// Package logtwice is logindirect with one more package between: the export data of
// logstep does not have loginit either (issue #1422).
package logtwice

import (
	"log"

	_ "example.com/fmtcross/logstep"
)

// F returns 7 in Go.
//
//lean:may_panic
//lean:ensures r == 1
func F() (r byte) {
	b := []byte{1}
	_, _ = log.Writer().Write(b)
	return b[0]
}
