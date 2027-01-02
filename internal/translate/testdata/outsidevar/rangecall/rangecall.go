// Package rangecall has a trusted function that can run a method of a caller in the package ranges (issue #1885).
package rangecall

import "example.com/outsidevar/ranges"

//lean:heap
type Node struct{ V int }

//lean:trusted
//lean:ensures true
func T() { ranges.Touch() }

//lean:requires n != nil
//lean:may_panic
//lean:ensures true
func F(n *Node) int {
	x := n.V
	T()
	Later()
	return n.V - x
}

//lean:trusted
//lean:ensures true
func Later() { ranges.Later() }
