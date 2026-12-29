// Package trustedwriter has //lean:trusted functions that give an io.Writer of the program
// whose Write only reads its argument (issue #1396).
package trustedwriter

import (
	"fmt"
	"io"
	"log"
)

type printer struct{ n int }

// Write changes a copy.
func (p printer) Write(b []byte) (int, error) {
	c := append([]byte(nil), b...)
	if len(c) > p.n {
		c[p.n] = 'x'
	}
	fmt.Printf("%s", c)
	return len(b), nil
}

//lean:trusted
func writer() io.Writer { return printer{1} }

//lean:trusted
func logger() *log.Logger { return log.New(printer{2}, "", 0) }

// F reads its slice after the writes.
//
//lean:may_panic
//lean:ensures r == 1
func F() (r byte) {
	b := []byte{1}
	w := writer()
	_, _ = w.Write(b)
	l := logger()
	_, _ = l.Writer().Write(b)
	_, _ = log.Writer().Write(b)
	return b[0]
}
