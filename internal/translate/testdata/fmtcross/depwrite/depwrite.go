// Package depwrite gives a slice to a method of an interface of the library (issue #911).
package depwrite

import (
	"compress/flate"
	"encoding/json"
	"io"
)

// Copy writes b to w.
func Copy(w io.Writer, b []byte) { w.Write(b) }

// Fill reads from r into b.
func Fill(r io.Reader, b []byte) { r.Read(b) }

type cursor struct{ n int }

// Next has no argument that it can keep.
func (c *cursor) Next() int { c.n++; return c.n }

// List has a method like it.
type List struct{ N int }

// Next gives the next number.
func (l *List) Next() int { l.N++; return l.N }

// Count uses both.
func Count() int { return (&cursor{}).Next() + (&List{}).Next() }

// Decode gives b to the UnmarshalJSON of v.
func Decode(b []byte, v any) { json.Unmarshal(b, v) }

// Full reads from r into b.
func Full(r io.Reader, b []byte) { io.ReadFull(r, b) }

// Dict calls a method of an interface that no function of the library gets here.
func Dict(r flate.Resetter, b []byte) { r.Reset(nil, b) }
