// Package selfslice cuts the capacity of a parameter to its length, so that no copy can
// go past it. The model has no capacity, and the slice stays the same.
package selfslice

//lean:requires len(dst) > 0
//lean:ensures len(dst) == len(old(dst)) && dst[0] == b
func Put(dst []byte, b byte) {
	dst = dst[:len(dst):len(dst)]
	dst[0] = b
}

// Fill has the statement in a branch, with two bounds.
//
//lean:ensures len(dst) == len(old(dst)) && result <= len(dst) && result <= len(src)
func Fill(dst, src []byte, cut bool) int {
	if cut {
		dst = dst[:len(dst)]
	}
	n := copy(dst, src)
	return n
}
