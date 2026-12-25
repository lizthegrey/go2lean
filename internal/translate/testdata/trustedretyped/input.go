// Package trustedretyped has //lean:trusted functions that use unsafe and give
// back no memory with another type.
package trustedretyped

import "unsafe"

type S struct {
	b []byte
	n uint64
}

// Same gives the bytes of s.b with the type that they have.
//
//lean:trusted
//lean:requires s != nil && 0 < len(s.b)
func (s *S) Same() []byte { return unsafe.Slice((*byte)(unsafe.Pointer(&s.b[0])), len(s.b)) }

//lean:trusted
//lean:requires s != nil
func (s *S) Data() []byte { return unsafe.Slice(unsafe.SliceData(s.b), len(s.b)) }

// Load reads the memory with another type, and gives a number.
//
//lean:trusted
//lean:requires 8 <= len(b)
func Load(b []byte) uint64 { return *(*uint64)(unsafe.Pointer(&b[0])) }

//lean:trusted
//lean:requires s != nil
func (s *S) Low() byte { return unsafe.Slice((*byte)(unsafe.Pointer(&s.n)), 8)[0] }

// Fill writes the memory with another type.
//
//lean:trusted
//lean:requires s != nil
func (s *S) Fill() { *(*uint32)(unsafe.Pointer(&s.n)) = 1 }

// Copy gives new memory.
//
//lean:trusted
//lean:requires s != nil
func (s *S) Copy() []byte {
	return append([]byte(nil), unsafe.Slice((*byte)(unsafe.Pointer(&s.n)), 8)...)
}
