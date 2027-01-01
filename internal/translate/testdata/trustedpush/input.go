// Package trustedpush has methods with a name of an interface of the library that the library
// cannot call, because their parameter has another type. They can keep it (issue #911).
package trustedpush

import (
	"bytes"
	"io"
)

type box struct{ b []byte }

type stack struct{ xs [][]byte }

// Push is not the one of heap.Interface.
func (s *stack) Push(b []byte) { s.xs = append(s.xs, b) }

// Set is not the one of flag.Value.
func (s *stack) Set(b []byte) { s.xs = append(s.xs[:0], b) }

//lean:trusted
func Fill(q *box, b []byte) { io.ReadFull(bytes.NewReader([]byte{1}), b); q.b = nil }
