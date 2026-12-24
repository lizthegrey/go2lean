// Package minus has contracts in the words of a Lean module.
//
//lean:import Notation
package minus

// within says that n is a position in s, or its end.
//
//lean:def Bridge.within n.toInt s.data
func within(s []byte, n int) bool { return 0 <= n && n <= len(s) }

// F gives a position in s.
//
//lean:requires len(s) > 0
//lean:ensures within(s, result)
func F(s []byte) int {
	return len(s) - 1
}
