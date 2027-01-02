// Package wreject writes the memory of a //lean:reads field of a package below the one that
// it calls, while the field can be read.
package wreject

import (
	"example.com/depreads/f"
	"example.com/depreads/w"
)

//lean:requires len(in) > 0
func Write(in []byte) *w.Frame {
	w := &w.Frame{}
	w.Reset(in)
	in[0] = 1
	return w
}

//lean:requires len(in) > 0
func Direct(in []byte) int {
	r := &f.Reader{}
	r.Reset(in[:1])
	in[0] = 1
	return r.Len()
}

// Boxed puts the value with the field where the pairs do not follow it.
//
//lean:ensures true
func Boxed(in []byte) any {
	var r f.Reader
	r.Reset(in)
	return r
}

// Deferred uses the value with the field in a deferred call.
//
//lean:ensures true
func Deferred(w *w.Frame, in []byte) { defer w.Reset(in) }
