// Package selfslicereject changes a parameter that the function writes to another part of
// its memory, or to another slice.
package selfslicereject

//lean:requires 0 < len(b) && len(b) <= len(dst)
//lean:ensures true
func OtherLength(dst, b []byte) {
	dst = dst[:len(b):len(b)]
	dst[0] = 1
}

//lean:requires len(b) > 0
//lean:ensures true
func OtherSlice(dst, b []byte) {
	dst = b[:len(b):len(b)]
	dst[0] = 1
}

//lean:requires len(dst) > 1
//lean:ensures true
func Low(dst []byte) {
	dst = dst[1:len(dst):len(dst)]
	dst[0] = 1
}

//lean:requires len(dst) > 0
//lean:ensures true
func Shadow(dst []byte) {
	len := func(b []byte) int { return 1 }
	dst = dst[:len(dst):len(dst)]
	dst[0] = 1
}
