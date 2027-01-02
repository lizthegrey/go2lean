// Package wheap has a //lean:heap type, so it cannot have a //lean:reads field of its own,
// nor use a function that sets one of another package.
package wheap

import "example.com/depreads/f"

//lean:heap
type Node struct {
	next *Node
	n    int
}

//lean:requires n != nil
func (n *Node) Set(k int) { n.n = k }

//lean:ensures true
func Direct(in []byte) int {
	var r f.Reader
	r.Reset(in)
	return r.Len()
}
