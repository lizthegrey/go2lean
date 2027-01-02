// Package assertion has a trusted function that can run a method of a caller that the package asserts finds (issue #1885).
package assertion

import "example.com/outsidevar/asserts"

//lean:heap
type Node struct{ V int }

//lean:trusted
//lean:ensures true
func T() { asserts.Touch() }

//lean:requires n != nil
//lean:may_panic
//lean:ensures true
func F(n *Node) int {
	x := n.V
	T()
	return n.V - x
}
