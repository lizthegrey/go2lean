// Package trustedlostresult has the forms of trustedlostresultreject where no
// write comes between the call and a use of the result, and functions that give
// back new memory, or that of another parameter.
package trustedlostresult

import (
	"bytes"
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

// twoEqual calls a function of the library that keeps none of its arguments.
//
//lean:trusted
//lean:ensures len(r0) == 1 && len(r1) == 1 && r1[0] == 0
func twoEqual() (r0, r1 []byte) {
	r0 = make([]byte, 1)
	r1 = make([]byte, 1)
	if !bytes.Equal(r0, r1) {
		panic("not equal")
	}
	return r0, r1
}

//lean:ensures result == 0
func WriteEqual() byte {
	r0, r1 := twoEqual()
	r0[0] = 9
	return r1[0]
}

type inner struct {
	p []byte
	n int
}
type inner1 struct{ d inner }
type inner2 struct{ c inner1 }
type inner3 struct{ b inner2 }

// deep has one slice, more than three fields down.
//
//lean:trusted
//lean:ensures len(r.b.c.d.p) == 1 && r.b.c.d.p[0] == 0
func deep() (r inner3) {
	func() { r.b.c.d.p = make([]byte, 1) }()
	return r
}

//lean:ensures result == 9
func WriteDeep() byte {
	r := deep()
	r.b.c.d.p[0] = 9
	return r.b.c.d.p[0]
}
