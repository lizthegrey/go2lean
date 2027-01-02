// Package ok has trusted functions that use a node and another package, and give back no
// address of a place in the node (issue #1095).
package ok

import "example.com/heapnamedep/lib"

//lean:heap
type P struct{ N int }

//lean:trusted
//lean:ensures true
func ok1(p *P) []int { return []int{p.N, lib.Len("a")} }

//lean:trusted
//lean:ensures true
func ok2(p *P) int { return *lib.First(p).(*int) }

//lean:trusted
//lean:ensures true
func ok3(p *P) error { return lib.Save(p) }

//lean:trusted
//lean:ensures true
func ok4(p *P) (*P, error) { return p, lib.Save(p) }

// The package lib has a variable hook, but no call of it gives an address.
//
//lean:trusted
//lean:ensures true
func ok5(p *P) { lib.First(p) }
