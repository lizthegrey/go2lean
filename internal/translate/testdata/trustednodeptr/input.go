// Package trustednodeptr has a trusted function that gives the library a pointer to a struct with a
// node in it: the decoder writes the node (issue #1895).
package trustednodeptr

import "encoding/json"

//lean:heap
type Node struct{ V int }

type Cache struct{ L *Node }

//lean:trusted
//lean:ensures c.L == old(c.L)
func Decode(b []byte, c *Cache) { _ = json.Unmarshal(b, c) }

//lean:requires c != nil && c.L != nil
//lean:may_panic
//lean:ensures true
func F(b []byte, c *Cache) int {
	n := c.L
	x := n.V
	Decode(b, c)
	return n.V - x
}
