// Package dep has nodes that the other packages reach through its structs.
package dep

//lean:heap
type Node struct {
	V    int
	Next *Node
}

// Cache has a node in a field of its own.
type Cache struct{ l *Node }

// Open has a node in a field that each package can use.
type Open struct{ L *Node }

// Emb has an embedded node.
type Emb struct{ *Node }

func (c *Cache) Node() *Node { return c.l }

func (c *Cache) Get() int { return c.l.V }
