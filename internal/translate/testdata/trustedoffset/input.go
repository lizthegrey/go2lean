// Package trustedoffset has //lean:trusted functions that read and write a number
// at an offset in the memory of a slice. They keep nothing of it, though the
// package has a variable that could hold it.
package trustedoffset

import "unsafe"

// At reads a number at an offset, with another type than the memory.
//
//lean:trusted
//lean:requires 0 <= i && i+8 <= len(b)
func At(b []byte, i int) uint64 {
	return *(*uint64)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), i))
}

var pool [][]byte

// Set writes a number at an offset. It keeps nothing, so b is not in pool.
//
//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures len(b) == len(old(b)) && b[i] == v
func Set(b []byte, i int, v byte) {
	*(*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), i)) = v
}

// SetNext gives a part of its slice to Set, which keeps nothing of it.
//
//lean:trusted
//lean:requires 0 <= i && i+1 < len(b)
//lean:ensures len(b) == len(old(b)) && b[i+1] == v
func SetNext(b []byte, i int, v byte) { Set(b[1:], i, v) }

//lean:requires 0 < len(b)
//lean:ensures len(b) == len(old(b)) && b[0] == 3
func SetFirst(b []byte) { Set(b, 0, 3) }

func Pooled() int { return len(pool) }

func Grow() { pool = append(pool, nil) }

type reader struct {
	in  []byte
	off int
}

// Next loads from a slice in a struct.
//
//lean:trusted
//lean:requires r != nil && 0 <= r.off && r.off < len(r.in)
//lean:ensures r != nil && len(r.in) == len(old(r.in))
func (r *reader) Next() byte { return *(*byte)(unsafe.Add(unsafe.Pointer(&r.in[0]), r.off)) }

// Twice calls a method that does.
//
//lean:trusted
//lean:requires r != nil && 0 <= r.off && r.off < len(r.in)
//lean:ensures r != nil && len(r.in) == len(old(r.in))
func Twice(r *reader) byte { return r.Next() + r.Next() }
