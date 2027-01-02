// Package lib has nodes that it writes itself (issue #1785).
package lib

//lean:heap
type Node struct {
	V    int
	Next *Node
}

// List has a node in a field: an importer can hold a List.
type List struct {
	Head *Node
	Len  int
}

// Embeds has the fields of the node as its own.
type Embeds struct {
	*Node
	X int
}

var last *Node

func New(v int) *Node {
	n := &Node{V: v}
	last = n
	return n
}

func NewList() List { return List{Head: New(1), Len: 1} }

// Bump writes the node that New made last.
func Bump() {
	if last != nil {
		last.V = 7
	}
}

func (n *Node) Get() int { return 1 }

// Opt has no node, and its type argument can be one.
type Opt[T any] struct{ Set bool }
