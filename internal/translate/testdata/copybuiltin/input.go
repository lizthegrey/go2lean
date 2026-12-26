// Package copybuiltin has the builtin copy (issue #449, and the pool of
// google/uuid, #489): copy(dst, src) gives the count and the new dst, which
// the caller takes back as for any call that writes a slice.
package copybuiltin

// CopyArr copies into a local array.
//
//lean:requires len(src) <= 8
//lean:ensures result == len(src)
func CopyArr(src []byte) int {
	var a [8]byte
	n := copy(a[:], src)
	return n + int(a[0])*0
}

// CopyPart copies to the tail of a local array.
//
//lean:ensures result >= 0
func CopyPart(src []byte) int {
	var a [8]byte
	copy(a[2:], src)
	return int(a[2]) + int(a[7]) + int(a[0])
}

// Fill writes a parameter: the caller gets the new value.
func Fill(dst []int, src []int) int {
	n := copy(dst, src)
	return n*100 + len(dst)
}

// CopyStr copies a string into a byte slice.
func CopyStr(s string) int {
	b := make([]byte, 4)
	n := copy(b, s)
	return n*1000 + int(b[0]) + int(b[3])
}

// Shift copies a slice onto a part of itself: the result is the one of
// memmove, because the model reads the source as a value.
func Shift(xs []int) int {
	return copy(xs[1:], xs)
}

// S has a slice that a pointer parameter reaches.
type S struct{ xs []int }

// Field writes the slice of a struct behind a pointer parameter.
func Field(s *S, src []int) int {
	return copy(s.xs, src)
}

// Parts copies a part of a slice, and counts.
//
//lean:requires 0 <= di && di <= len(dst) && 0 <= an && an <= len(src)
//lean:ensures di <= result && result <= len(dst) && len(dst) == len(old(dst))
func Parts(dst, src []byte, di, an int) int {
	n := copy(dst[di:], src[an:])
	return di + n
}

// Add adds the count to a variable.
func Add(dst, src []byte, di int) int {
	di += copy(dst[di:], src)
	di += copy(dst[di:], src[1:3])
	return di
}

// Ret returns the count.
func Ret(dst, src []byte, di, an int) int {
	return copy(dst[di:], src[an:])
}

// Overlap copies a part of a slice onto another part, as memmove does.
func Overlap(xs []byte, i, j, k int) int {
	return copy(xs[i:], xs[j:k])
}
