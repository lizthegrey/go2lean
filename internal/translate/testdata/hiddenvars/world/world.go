// Package world has no state of its own, and the package that it calls has none in the model:
// Mem has the world only (issue #1891).
package world

import "example.com/hidden/only"

//lean:trusted
//lean:ensures true
func Touch() { only.Touch() }

//lean:trusted
//lean:ensures true
func Failed() bool { return only.Failed() }

//lean:ensures result == n
func Use(n int) int {
	Touch()
	return n
}
