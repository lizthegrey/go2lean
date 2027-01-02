// Package field has a type that its Lean module changes.
//
//lean:import Field
package field

// within says that n is a position in s, or its end.
//
//lean:def Bridge.within n.toInt s.data
func within(s []byte, n int) bool { return 0 <= n && n <= len(s) }

// T has a number that F does not use.
type T struct{ n uint16 }

// F gives a position in s.
//
//lean:ensures within(s, result)
func F(t T, s []byte) int {
	return len(s)
}
