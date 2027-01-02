// Package trusteddotreject has //lean:trusted functions that give memory another type
// with a dot import of unsafe (issue #1205). Each one is an error.
package trusteddotreject

import . "unsafe"

//lean:trusted
func DotText(b []byte) string { return String(&b[0], len(b)) }

//lean:trusted
func DotBytes(s string) []byte { return Slice(StringData(s), len(s)) }

func dotText(b []byte) string { return String(SliceData(b), len(b)) }

// DotCall loses the memory in a channel, and then calls a function that gives it
// another type.
//
//lean:trusted
func DotCall(b []byte) string {
	c := make(chan []byte, 1)
	d := c
	c <- b
	return dotText(<-d)
}
