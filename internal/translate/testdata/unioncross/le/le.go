// Package le has a generic function with a union constraint.
package le

type Index interface{ int | uint8 }

// At is b[i].
//
//lean:may_panic
func At[I Index](b []byte, i I) byte { return b[i] }
