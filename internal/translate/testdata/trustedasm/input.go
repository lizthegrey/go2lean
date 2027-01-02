// Package p calls a function with no body, as one in assembly, from a trusted
// function: the model does not know what it writes or reads.
package p

//go:noescape
func fill(dst []byte, v byte)

// Fill sets every byte of dst to v.
//
//lean:trusted
//lean:ensures len(dst) == len(old(dst))
func Fill(dst []byte, v byte) { fill(dst, v) }

// First is not 1: Fill changes b[0].
//
//lean:requires len(b) > 0 && b[0] == 1
//lean:ensures len(b) == len(old(b))
func First(b []byte) byte {
	Fill(b, 2)
	return b[0]
}
