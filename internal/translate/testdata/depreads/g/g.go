// Package g uses the exported method of package f that puts the memory of its argument
// in a //lean:reads field. Nothing here sees a write of the memory while the field can
// be read.
package g

import "example.com/depreads/f"

//lean:ensures true
func Direct(src []byte) int {
	var r f.Reader
	r.Reset(src)
	return r.Len()
}

//lean:trusted
//lean:requires r != nil
func reset(r *f.Reader, src []byte) { r.Reset(src) }

//lean:ensures true
func Trusted(src []byte) int {
	var r f.Reader
	reset(&r, src)
	return r.Len()
}

// Len does not use the method.
//
//lean:requires r != nil
//lean:ensures true
func Len(r *f.Reader) int { return r.Len() }
