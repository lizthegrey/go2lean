// Package genericcall has a trusted function that can run a method of a caller in the package generic (issue #1885).
package genericcall

import "example.com/outsidevar/generic"

//lean:heap
type Node struct{ V int }

//lean:trusted
//lean:ensures true
func T() { generic.Touch() }

//lean:requires n != nil
//lean:may_panic
//lean:ensures true
func F(n *Node) int {
	x := n.V
	T()
	return n.V - x
}
