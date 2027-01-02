// Package lostlinestext has comments that are text, and no part of a contract (issue #1315).
package lostlinestext

// Lean reads the name of a directive only after the slashes. This is in
// Lean. Heap is a directive too, as the lean:heap line of a type.
//
// //lean:requires n > 100
//
//lean:requires s != "http://x" && s != "/*" && '/' != n && "\"//" != s
//lean:ensures result == n/2
func F(s string, n int) int {
	// Lean requires no line here.
	return n / 2
}

// G has no contract of its own, so this is text:
// && is the operator.
func G() int { return 1 }

//lean:trusted the body is in C // see the other file
//lean:ensures result > 0
func H() int { return 1 }
