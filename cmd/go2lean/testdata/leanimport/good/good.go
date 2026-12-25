// Package good has contracts in the words of a Lean module.
//
//lean:import Bridge
package good

// within says that n is a position in s, or its end.
//
//lean:def Bridge.within n.toInt s.data
func within(s []byte, n int) bool { return 0 <= n && n <= len(s) }

// half says that n is half of the length of s.
//
//lean:def Bridge.half n.toInt s.data
func half(s []byte, n int) bool { return n == len(s)/2 }

// F gives a position in s.
//
//lean:ensures within(s, result) && half(s, result)
func F(s []byte) int {
	return len(s) / 2
}
