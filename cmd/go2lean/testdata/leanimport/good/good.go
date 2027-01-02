// Package good has contracts in the words of a Lean module.
//
//lean:import Bridge
//lean:import «my-specs».Table
package good

// within says that n is a position in s, or its end.
//
//lean:def Bridge.within n.toInt s.data
func within(s []byte, n int) bool { return 0 <= n && n <= len(s) }

// half says that n is half of the length of s.
//
//lean:def Bridge.half n.toInt s.data
func half(s []byte, n int) bool { return n == len(s)/2 }

// Table is a table of positions.
type Table struct{ at [4]int }

// ok is a definition on a method, in another module.
//
//lean:def TableSpec.first t.«at».data
func (t Table) ok() bool { return t.at[0] == 0 }

// F gives a position in s.
//
//lean:requires t.ok()
//lean:ensures within(s, result) && half(s, result)
func F(t Table, s []byte) int {
	return len(s) / 2
}
