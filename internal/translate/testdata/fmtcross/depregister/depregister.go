// Package depregister registers a writer that changes the memory of its caller.
package depregister

import (
	"io"
	"log"
)

// Tail has the length of the last line.
type Tail struct{ N int }

func (t *Tail) Write(b []byte) (int, error) { t.N = len(b); return len(b), nil }

// Setup logs to t.
func Setup(t *Tail) { log.SetOutput(t) }

// Set logs to w, a writer that this package does not know.
func Set(w io.Writer) { log.SetOutput(w) }
