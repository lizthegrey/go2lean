// Package quiet imports a Lean module that changes the division, and divides nothing.
//
//lean:import Inst
package quiet

// Within says that n is a position in s, or its end.
//
//lean:def Bridge.within n.toInt s.data
func Within(s []byte, n int) bool { return 0 <= n && n <= len(s) }

// End gives the end of s.
//
//lean:ensures Within(s, result)
func End(s []byte) int { return len(s) }
