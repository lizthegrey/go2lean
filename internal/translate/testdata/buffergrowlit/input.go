package main

import "bytes"

func call(f func() int) int { return f() }

// Grow in a function literal that is a value cannot read an input: rejected
// (issue #482). In a literal that the function only calls it can (bufferarg).
func Check() int {
	return call(func() int {
		var b bytes.Buffer
		b.Grow(1024)
		return b.Len()
	})
}
