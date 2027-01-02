// Package leanimport has contracts that call the definitions of Lean modules
// of the user.
//
//lean:import Spec.Chunk
//lean:import «my-specs».Table

//lean:import Spec.Chunk

package leanimport

// fits is a definition for contracts, in the words of Spec.Chunk.
//
//lean:def Spec.Chunk.fits src.data n.toInt
func fits(src []byte, n int) bool { return n <= len(src) }

// Table is a table of positions.
type Table struct{ at [4]int }

// ok is a definition on a method.
//
//lean:def Spec.Table.ok t.«at».data
func (t Table) ok() bool { return true }

// Half gives half of the length.
//
//lean:requires t.ok()
//lean:ensures fits(src, result)
func Half(t Table, src []byte) int {
	return len(src) / 2
}
