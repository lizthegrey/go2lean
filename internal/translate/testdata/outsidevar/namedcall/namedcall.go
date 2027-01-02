// Package namedcall has a trusted function that can run a method of a caller in the package named (issue #1885).
package namedcall

import "example.com/outsidevar/named"

//lean:heap
type Node struct{ V int }

//lean:trusted
//lean:ensures true
func T() { named.Touch() }

//lean:requires n != nil
//lean:may_panic
//lean:ensures true
func F(n *Node) int {
	x := n.V
	T()
	return n.V - x
}
