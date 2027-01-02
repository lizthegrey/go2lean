// Package written has a trusted function that can run the Error method of a value that the package writer gave (issue #1885).
package written

import "example.com/outsidevar/exported"

//lean:heap
type Node struct{ V int }

//lean:trusted
//lean:ensures true
func T() { exported.Touch() }

//lean:requires n != nil
//lean:may_panic
//lean:ensures true
func F(n *Node) int {
	x := n.V
	T()
	return n.V - x
}
