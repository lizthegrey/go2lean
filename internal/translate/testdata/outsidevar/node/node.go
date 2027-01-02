// Package node has a trusted function that can run the Error method of a caller, which can write each node (issue #1885).
package node

import "example.com/outsidevar/other"

//lean:heap
type Node struct{ V int }

//lean:trusted
//lean:ensures true
func T() { other.Touch() }

//lean:requires n != nil
//lean:may_panic
//lean:ensures true
func F(n *Node) int {
	x := n.V
	T()
	return n.V - x
}
