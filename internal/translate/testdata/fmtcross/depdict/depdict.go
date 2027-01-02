// Package depdict has a method of the library's flate.Resetter that keeps its second argument
// (issue #911).
package depdict

import "io"

// Dict keeps a slice.
type Dict struct{ B []byte }

// Reset keeps b.
func (d *Dict) Reset(_ io.Reader, b []byte) error { d.B = b; return nil }
