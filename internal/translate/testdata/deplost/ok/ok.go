// Package ok has a trusted function whose result is new memory from
// another package.
package ok

import "example.com/deplost/hide"

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func copy(b []byte, i int) *byte { return hide.Copy(&b[i]) }

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func Copy(b []byte, i int) byte {
	p := copy(b, i)
	b[i]++
	return *p
}
