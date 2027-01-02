// Package logwriter uses the writer of the log package. It has no //lean:trusted function,
// and its own io.Writer only reads its argument (issue #1396).
package logwriter

import (
	"io"
	"log"
	"os"
)

type S struct{ n int }

func (s S) Write(b []byte) (int, error) { return pass(os.Stdout, b[s.n:]) }

func pass(w io.Writer, b []byte) (int, error) { return w.Write(b) }

//lean:may_panic
//lean:ensures r == 1
func F() (r byte) {
	b := []byte{1}
	_, _ = log.Writer().Write(b)
	return b[0]
}
