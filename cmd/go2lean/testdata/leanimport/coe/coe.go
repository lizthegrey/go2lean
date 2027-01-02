// Package coe has contracts in the words of a Lean module.
//
//lean:import Coe
package coe

// within says that n is a position in s, or its end.
//
//lean:def Bridge.within n.toInt s.data
func within(s []byte, n int) bool { return 0 <= n && n <= len(s) }

// F gives a position in s.
//
//lean:ensures within(s, result)
//lean:ensures result == len(s)
func F(s []byte) int {
	return len(s)
}
