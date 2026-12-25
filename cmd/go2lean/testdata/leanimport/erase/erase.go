// Package erase has a contract that its Lean module removes.
//
//lean:import Erase
package erase

// within says that n is a position in s, or its end.
//
//lean:def Bridge.within n.toInt s.data
func within(s []byte, n int) bool { return 0 <= n && n <= len(s) }

// _F breaks its contract. Lean uses names with an underscore for its own
// declarations, so the check must not think that this is one of them.
//
//lean:ensures within(s, result) && result == 7
func _F(s []byte) int {
	return len(s) - 1
}
