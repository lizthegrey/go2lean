// Package syncpoolstrict has a pool and no contract, so go2lean translates each
// declaration. The pool itself has no model, and needs none.
package syncpoolstrict

import "sync"

var tables sync.Pool

// First gives an element of a table with unknown contents.
func First() int {
	t, ok := tables.Get().(*[4]int)
	if !ok {
		t = new([4]int)
	}
	x := t[0]
	tables.Put(t)
	return x
}
