// Package p calls a function with no body from a function that is translated.
package p

func fill(dst []byte, v byte)

//lean:trusted
//lean:ensures len(dst) == len(old(dst))
func Fill(dst []byte, v byte) { fill(dst, v) }

//lean:ensures len(b) == len(old(b))
func Twice(b []byte) {
	Fill(b, 1)
	fill(b, 2)
}
