// Package r uses lib with none of its nodes, so it gets no copy.
package r

import "example.com/copynodes/lib"

//lean:may_panic
func Bump() int { return lib.Bump() }
