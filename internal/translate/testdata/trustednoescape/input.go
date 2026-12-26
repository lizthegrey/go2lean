// Package trustednoescape calls functions with no body from trusted functions,
// next to a sync.Pool and package-level variables that could hold the
// arguments. A //go:noescape line promises that the body keeps no argument.
package trustednoescape

import "sync"

type table struct {
	table [16]uint16
	inUse [2]uint32
	n     int
}

var pool = sync.Pool{New: func() any { return new(table) }}

//go:noescape
func block(src, dst []byte, table *[16]uint16, inUse *[2]uint32) int

// Block is block.
//
//lean:trusted
//lean:requires table != nil && inUse != nil
//lean:ensures table != nil && inUse != nil && len(dst) == len(old(dst))
//lean:ensures 0 <= result && result <= len(dst)
func Block(src, dst []byte, table *[16]uint16, inUse *[2]uint32) int {
	return block(src, dst, table, inUse)
}

// Compress lends two fields of c to Block.
//
//lean:requires c != nil
//lean:ensures c != nil && c.n == result && len(dst) == len(old(dst))
func (c *table) Compress(src, dst []byte) int {
	c.n = Block(src, dst, &c.table, &c.inUse)
	return c.n
}

// count calls no method of this package: it gets only numbers.
//
//go:noescape
func count(src []byte) int

// Count is count.
//
//lean:trusted
func Count(src []byte) int { return count(src) }

type Named struct{ s string }

func (n *Named) String() string { return n.s }

// Same stays the same after Count.
//
//lean:requires n != nil
//lean:ensures result == n.s
func Same(n *Named, src []byte) string {
	Count(src)
	return n.s
}
