// Package hookcallers has methods that give their argument back in an error, and calls of the
// standard library that cannot run them: Scan is for a database, and UnmarshalJSON for package
// encoding/json (issue #1692).
package hookcallers

import (
	"bytes"
	"fmt"
	"io"
)

type bad struct{ v any }

func (b *bad) Error() string { return "bad" }

type ID [4]byte

func (id *ID) Scan(src any) error { return &bad{src} }

func (id *ID) UnmarshalJSON(b []byte) error { return &bad{b} }

func (id *ID) UnmarshalText(b []byte) error { return &bad{b} }

// Fill reads all of b.
func Fill(r io.Reader, b []byte) error {
	_, err := io.ReadFull(r, b)
	return err
}

// Text prints b in a buffer.
func Text(b []byte) string {
	var buf bytes.Buffer
	fmt.Fprintf(&buf, "%d", len(b))
	return buf.String()
}

type box struct{ b []byte }

//lean:trusted
func Read(q *box, b []byte) { io.ReadFull(bytes.NewReader([]byte{1}), b); q.b = nil }
