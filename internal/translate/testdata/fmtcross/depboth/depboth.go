// Package depboth gives a slice to a method of its own interface and to one of the library
// (issue #911).
package depboth

import "io"

// Putter is an interface that another package has a type for.
type Putter interface{ Put([]byte) }

// Log gets what Both writes.
var Log io.Writer

// Both gives b to v and to Log.
func Both(v Putter, b []byte) { v.Put(b); Log.Write(b) }

// From gives b to the value of f.
func From(f func() Putter, b []byte) { both(f(), b) }

func both(v Putter, b []byte) { v.Put(b) }
