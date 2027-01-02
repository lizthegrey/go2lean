// Package state has a trusted function that can run the Error method of a caller, which can call
// Inc (issue #1885).
package state

import "example.com/outsidevar/other"

var count int

func Inc() { count++ }

//lean:trusted
//lean:ensures true
func T() { other.Touch() }

//lean:ensures true
func F() int {
	x := count
	T()
	return count - x
}
