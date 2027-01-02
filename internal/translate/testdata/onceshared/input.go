// Package onceshared calls Do of a sync.Once that another goroutine can reach. Do can wait for the
// function of that goroutine, so the struct that holds the sync.Once is unknown after the call, and
// the nodes that it reaches (issue #1937).
package onceshared

import (
	"sync"
	"sync/atomic"
)

type C struct {
	once, last sync.Once
	ready      atomic.Int64
	n          int
}

func Do(c *C) bool {
	n := c.n
	c.once.Do(func() {})
	return n == c.n
}

func Two(c *C) bool {
	c.once.Do(func() {})
	n := c.n
	c.ready.Store(1)
	c.last.Do(func() {})
	return n == c.n
}

func Called(c *C) bool {
	n := c.n
	Do(c)
	return n == c.n
}

func InLoop(c *C, k int) bool {
	n := c.n
	for range k {
		c.once.Do(func() {})
	}
	return n == c.n
}

func Element(s []C) int {
	s[0].once.Do(func() {})
	return s[0].n
}

// Local has a sync.Once of its own: no other goroutine can reach it.
func Local(c *C) bool {
	var o sync.Once
	n := c.n
	o.Do(func() {})
	return n == c.n
}

func Value(c C) int {
	c.once.Do(func() {})
	return c.n
}

//lean:heap
type Node struct{ v int }

type Holder struct {
	once sync.Once
	node *Node
}

//lean:may_panic
func Behind(h *Holder) bool {
	n := h.node
	v := n.v
	h.once.Do(func() {})
	return v == n.v
}
