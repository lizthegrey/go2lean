package main

// Only make has a limit of size, as docs/subset.md says.

var p = new([1 << 46]byte)

var s = "a"

var n int

func init() {
	for i := 0; i < 1<<62; i++ {
		n++
	}
	for i := 0; i < 60; i++ {
		s += s
	}
}

// main does nothing.
//
//lean:system
func main() {}
