// Package q has assembly that a trusted function calls, and Raw, which has no
// contract, calls too. It translates if no package that go2lean translates
// imports it.
package q

//go:noescape
func fill(dst []byte)

//lean:trusted
//lean:ensures len(dst) == len(old(dst))
func Fill(dst []byte) { fill(dst) }

func Raw(dst []byte) { fill(dst) }
