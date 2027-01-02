// Package clearbuiltin has the builtin clear of a slice: clear(s) gives the new
// s, which the caller takes back as for copy.
package clearbuiltin

// Param writes a parameter: the caller gets the new value.
func Param(s []int) { clear(s) }

// Caller sees the zeros that Param writes.
//
//lean:requires len(s) > 1
//lean:ensures result == 0
func Caller(s []int) int {
	s[1] = 7
	Param(s)
	return s[1]
}

// Part clears a part of a slice.
//
//lean:requires len(s) > 3
//lean:ensures result == 5
func Part(s []int) int {
	s[0], s[1], s[3] = 2, 9, 3
	clear(s[1:3])
	return s[0] + s[1] + s[2] + s[3]
}

// Local clears a local array.
//
//lean:ensures result == 0
func Local() int {
	a := [4]int{1, 2, 3, 4}
	clear(a[:])
	return a[0] + a[3]
}

// Array clears an array behind a pointer.
//
//lean:requires p != nil
func Array(p *[8]uint16) { clear(p[:]) }

// T has an array.
type T struct {
	n   int
	arr [8]uint16
}

// Field clears an array in a struct behind a pointer.
//
//lean:requires t != nil
//lean:ensures t.n == old(t.n)
func Field(t *T) { clear(t.arr[:]) }

// Rows has elements whose zero value is not the default of Lean.
func Rows(rows [][2]int) { clear(rows) }

// Alias reads the cleared array through a second name of the pointer.
//
//lean:requires p != nil && len(*p) == 8
//lean:ensures result == 0
func Alias(p *[8]byte) byte {
	q := p
	clear(p[:])
	return q[0]
}
