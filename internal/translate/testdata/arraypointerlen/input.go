// Package arraypointerlen has contracts with len(p) for a pointer to an array.
// Go makes it a constant, 4 for a nil p too, so it does not tell a proof the
// size of the array (issue #1213).
package arraypointerlen

// Len has it in each kind of contract.
//
//lean:requires p == nil || len(p) == 4
//lean:ensures len(old(p)) + result == 4
func Len(p *[4]int) int {
	n := 0
	//lean:invariant 0 <= i && i <= len(p)
	//lean:decreases len(p) - i
	for i := 0; i < len(p); i++ {
	}
	return n
}
