// Package given has a trusted function that runs a method of a value that the package switches gives (issue #1885).
package given

import "example.com/outsidevar/switches"

//lean:heap
type Node struct{ V int }

//lean:trusted
//lean:ensures true
func T() { switches.Get().Poke() }

//lean:requires n != nil
//lean:may_panic
//lean:ensures true
func F(n *Node) int {
	x := n.V
	T()
	return n.V - x
}
