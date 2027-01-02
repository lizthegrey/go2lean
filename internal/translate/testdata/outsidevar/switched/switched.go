// Package switched has a trusted function that can run a method of a caller that the package switches finds (issue #1885).
package switched

import "example.com/outsidevar/switches"

//lean:heap
type Node struct{ V int }

//lean:trusted
//lean:ensures true
func T() { switches.Touch() }

//lean:requires n != nil
//lean:may_panic
//lean:ensures true
func F(n *Node) int {
	x := n.V
	T()
	return n.V - x
}
