package multiwriter

import (
	"fmt"
	"io"
	"log"
	"os"
)

// Tee is the use of Kit (run.go, issue #928): the new writer replaces the
// variable.
//
//lean:ensures result0 >= 0
//lean:may_panic
func Tee(out, buf io.Writer, both bool) (int, error) {
	if both {
		out = io.MultiWriter(out, buf)
	}
	return out.Write([]byte("abc"))
}

// The writers can be files, and a call with no writer is permitted.
//
//lean:may_panic
func Files(w io.Writer) error {
	n := io.MultiWriter()
	if _, err := n.Write(nil); err != nil {
		return err
	}
	_, err := fmt.Fprintln(io.MultiWriter(os.Stdout, os.Stderr, w), "x")
	return err
}

func Logger(w io.Writer) *log.Logger {
	return log.New(io.MultiWriter(os.Stderr, w), "", 0)
}

// A writer of a writer.
//
//lean:ensures result0 >= 0
//lean:may_panic
func Nested(a, b io.Writer) (int, error) {
	return io.MultiWriter(io.MultiWriter(a), b).Write(nil)
}
