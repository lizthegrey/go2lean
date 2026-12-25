// Package trustedretypedreject has //lean:trusted functions that give the memory
// of a parameter back with another type. The model does not see that a write of
// the parameter changes the result, so each one is an error.
package trustedretypedreject

import "unsafe"

type S struct{ n uint64 }

type Item struct{ n uint64 }

type Q struct{ b []byte }

//lean:trusted
func (s *S) Field() []byte { return unsafe.Slice((*byte)(unsafe.Pointer(&s.n)), 8) }

//lean:trusted
func (s *S) Cast() Q {
	p := (*byte)(unsafe.Pointer(s))
	return Q{unsafe.Slice(p, 8)}
}

//lean:trusted
func (s *S) Number() (b []byte) {
	p := unsafe.Pointer(s)
	u := uintptr(p)
	b = unsafe.Slice((*byte)(unsafe.Pointer(u)), 8)
	return
}

//lean:trusted
func (s *S) Next() *uint32 { return (*uint32)(unsafe.Add(unsafe.Pointer(s), 4)) }

func bytesOf(p *uint64) []byte { return unsafe.Slice((*byte)(unsafe.Pointer(p)), 8) }

func bytesAt(p unsafe.Pointer) []byte { return unsafe.Slice((*byte)(p), 8) }

//lean:trusted
func (s *S) Helper() []byte { return bytesOf(&s.n) }

//lean:trusted
func (s *S) Address() []byte { return bytesAt(unsafe.Pointer(s)) }

//lean:trusted
func Words(x []uint64) []byte { return unsafe.Slice((*byte)(unsafe.Pointer(&x[0])), 8*len(x)) }

//lean:trusted
func Items(x []Item) []uint64 { return unsafe.Slice((*uint64)(unsafe.Pointer(&x[0])), len(x)) }

//lean:trusted
func Put(s *S, q *Q) { func() { q.b = unsafe.Slice((*byte)(unsafe.Pointer(s)), 8) }() }

func view(s *S) []byte

//lean:trusted
func Assembly(s *S) []byte { return view(s) }

//lean:trusted
func (s *S) Literal() []byte {
	f := func(p *uint64) []byte { return unsafe.Slice((*byte)(unsafe.Pointer(p)), 8) }
	return f(&s.n)
}
