// Package bad has trusted functions whose result has the memory of a
// parameter through a function of another package. A later write is an error.
package bad

import "example.com/deplost/hide"

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func same(b []byte, i int) *byte { return hide.Same(&b[i]) }

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func Same(b []byte, i int) byte {
	p := same(b, i)
	b[i]++
	return *p
}

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func unsafe(b []byte, i int) *byte { return hide.Unsafe(&b[i]) }

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func Unsafe(b []byte, i int) byte {
	p := unsafe(b, i)
	b[i]++
	return *p
}

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func channel(b []byte, i int) *byte { return hide.Channel(&b[i]) }

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func Channel(b []byte, i int) byte {
	p := channel(b, i)
	b[i]++
	return *p
}

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func closure(b []byte, i int) *byte { return hide.Closure(&b[i]) }

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func Closure(b []byte, i int) byte {
	p := closure(b, i)
	b[i]++
	return *p
}

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func trusted(b []byte, i int) *byte { return hide.Trusted(&b[i]) }

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func Trusted(b []byte, i int) byte {
	p := trusted(b, i)
	b[i]++
	return *p
}

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func slot(b []byte, i int) *byte { return hide.NewSlot(&b[i]).Get() }

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func Slot(b []byte, i int) byte {
	p := slot(b, i)
	b[i]++
	return *p
}
