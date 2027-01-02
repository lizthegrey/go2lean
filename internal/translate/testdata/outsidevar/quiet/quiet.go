// Package quiet has a trusted function that runs no method of a caller, so the nodes are the same after it (issue #1885).
package quiet

import "example.com/outsidevar/other"

//lean:heap
type Node struct{ V int }

//lean:trusted
//lean:ensures true
func T() { other.Quiet() }

//lean:requires n != nil
//lean:may_panic
//lean:ensures true
func F(n *Node) int {
	x := n.V
	T()
	return n.V - x
}
