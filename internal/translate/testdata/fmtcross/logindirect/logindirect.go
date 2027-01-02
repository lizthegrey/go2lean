// Package logindirect calls the writer of the logger, which loginit set. The export data of
// loginit does not have the package of the writer (issue #1422).
package logindirect

import (
	"log"

	_ "example.com/fmtcross/loginit"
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
