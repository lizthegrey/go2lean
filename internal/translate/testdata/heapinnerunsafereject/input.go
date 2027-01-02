// Package heapinnerunsafereject has a //lean:heap node in a node, and sees its place in
// memory (issue #1850).
package heapinnerunsafereject

import "unsafe"

//lean:heap
type N struct{ v int }

//lean:heap
type L struct {
	root N
	len  int
}

const Off = unsafe.Offsetof(L{}.len)

func Root(l *L) *N { return &l.root }
