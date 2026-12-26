// Package copybuiltinreject has the uses of copy that go2lean rejects
// (issue #449): each would let two names see the same memory, or write a
// variable that the model cannot give back.
package copybuiltinreject

var pool [8]byte

// Pool writes a package-level array.
func Pool(src []byte) int {
	return copy(pool[:], src)
}

// Same copies a slice to itself: the same slice twice in one call.
func Same(x []int) int {
	return copy(x, x)
}

// Keep copies into a slice that has a second name.
func Keep(dst, src []int) []int {
	y := dst
	copy(dst, src)
	return y
}

// Twice writes the first and reads the second.
func Twice(a, b []int) int {
	copy(a, b)
	a[0] = 7
	return a[0] + len(b)
}

// Caller gives the same slice for both.
func Caller(x []int) int {
	return Twice(x, x)
}

// S has a slice.
type S struct{ xs []int }

// Val writes the slice of a struct value: the caller sees it in Go.
func Val(s S, src []int) int {
	return copy(s.xs, src)
}

// Rows gives each row of src[1:] a second name in dst.
func Rows(dst, src [][]int) int {
	return copy(dst, src[1:])
}

// Pool3 reads a part of a package-level slice that a function changes.
func Pool3(dst []byte) int {
	return copy(dst, table[1:])
}

var table = []byte{1, 2, 3}

// SetTable changes it.
func SetTable() { table[0] = 9 }
