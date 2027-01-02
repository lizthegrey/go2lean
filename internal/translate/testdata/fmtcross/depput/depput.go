// Package depput gives a slice to a method of its own interface (issue #911).
package depput

// Putter is an interface that another package has a type for.
type Putter interface{ Put([]byte) }

// Give gives b to v.
func Give(v Putter, b []byte) { v.Put(b) }
