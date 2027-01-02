// Package heapnametrustedkeep has trusted functions that keep the address of a place in
// a node in a package-level variable (issue #1095).
package heapnametrustedkeep

import (
	"slices"
	"unsafe"
)

//lean:heap
type N struct{ n int }

var kept []*int

func Reset() { kept = nil }

//lean:trusted
//lean:ensures true
func k1(p *N) { kept = append(kept, &p.n) }

//lean:trusted
//lean:ensures true
func k2(p *N) { kept = slices.Collect(slices.Values([]*int{&p.n})) }

var cells []int

//lean:ensures true
func ResetCells() { cells = nil }

//lean:trusted
//lean:ensures true
func k3(p *N) { cells = unsafe.Slice((*int)(unsafe.Pointer(p)), 1) }
