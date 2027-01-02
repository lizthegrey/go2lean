// Package use calls the instances of a generic function of package le.
package use

import "example.com/unioncross/le"

// First infers the instance.
//
//lean:may_panic
func First(b []byte) byte { return le.At(b, 0) }

// Named names it.
//
//lean:may_panic
func Named(b []byte, i uint8) byte { return le.At[uint8](b, i) }
