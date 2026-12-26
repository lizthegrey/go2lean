// Package trustedlostresult has the forms of trustedlostresultreject where no
// write comes between the call and a use of the result, and functions that give
// back new memory, or that of another parameter.
package trustedlostresult

import (
	"sort"
	"unsafe"
)

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures len(b) == len(old(b)) && len(c) == len(old(c)) && b[i] == old(b)[i]
//lean:ensures result != nil && *result == b[i]
func at(b []byte, i int, c []byte) *byte { return (*byte)(unsafe.Pointer(&b[i])) }

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func Read(b []byte, i int, c []byte) byte {
	p := at(b, i, c)
	return *p
}

//lean:requires 0 <= i && i < len(b)
func WriteBefore(b []byte, i int, c []byte) byte {
	b[i]++
	p := at(b, i, c)
	return *p
}

//lean:requires 0 <= i && i < len(b) && i < len(c)
func WriteOther(b []byte, i int, c []byte) byte {
	p := at(b, i, c)
	c[i]++
	return *p
}

// sorted gives a copy, with a function literal in the body.
//
//lean:trusted
//lean:ensures len(b) == len(old(b)) && len(result) == len(b)
func sorted(b []int) []int {
	r := append([]int(nil), b...)
	sort.Slice(r, func(i, j int) bool { return r[i] < r[j] })
	return r
}

//lean:requires len(b) > 0
func WriteCopied(b []int) int {
	r := sorted(b)
	b[0]++
	return r[0]
}
