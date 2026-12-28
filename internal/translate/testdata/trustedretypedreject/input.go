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

//lean:trusted
func (s *S) Literal() []byte {
	f := func(p *uint64) []byte { return unsafe.Slice((*byte)(unsafe.Pointer(p)), 8) }
	return f(&s.n)
}

var last []byte

// ByValue writes the memory in a struct, which the model does not give back.
//
//lean:trusted
func ByValue(q Q, i int) {
	*(*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(q.b)), i)) = 1
}

// Bytes gives a slice of the array at an offset.
//
//lean:trusted
func Bytes(x []uint64, i int) []byte {
	return (*(*[4]byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(x)), i)))[:]
}

// Keep puts the memory at an offset in a variable of the package.
//
//lean:trusted
func Keep(b []byte, i int) {
	last = unsafe.Slice((*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), i)), 1)
}

// KeepData puts all the memory there.
//
//lean:trusted
func KeepData(b []byte) { last = unsafe.Slice(unsafe.SliceData(b), 1) }

func Last() int { return len(last) }

// Repoint makes the first pointer the second one, as a number.
//
//lean:trusted
func Repoint(b []*uint64) {
	*(*uint64)(unsafe.Add(unsafe.Pointer(&b[0]), 0)) = *(*uint64)(unsafe.Add(unsafe.Pointer(&b[0]), 8))
}

// RepointData is the same with unsafe.SliceData.
//
//lean:trusted
func RepointData(b []*uint64) {
	*(*uint64)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), 0)) = *(*uint64)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), 8))
}

type H struct {
	a    [1]uint64
	p, q []byte
}

// RepointField makes h.p start where h.q does, from the array next to them.
//
//lean:trusted
func RepointField(h *H) {
	x := unsafe.Pointer(unsafe.SliceData(h.a[:]))
	*(*uint64)(unsafe.Add(x, 8)) = *(*uint64)(unsafe.Add(x, 32))
}

//lean:trusted
func RepointElement(h *H) {
	x := unsafe.Pointer(&h.a[:][0])
	*(*uint64)(unsafe.Add(x, 8)) = *(*uint64)(unsafe.Add(x, 32))
}

// RepointHeader has the pointers of b as numbers.
//
//lean:trusted
func RepointHeader(b []*uint64) {
	bb := *(*[]uint64)(unsafe.Pointer(&b))
	x := unsafe.Pointer(unsafe.SliceData(bb))
	*(*uint64)(unsafe.Add(x, 0)) = *(*uint64)(unsafe.Add(x, 8))
}

// move does it for a function that calls it. Its own parameter holds no memory.
//
//lean:trusted
func move(s []uint64) {
	x := unsafe.Pointer(unsafe.SliceData(s))
	*(*uint64)(unsafe.Add(x, 0)) = *(*uint64)(unsafe.Add(x, 8))
}

//lean:trusted
func RepointHelper(b []*uint64) { move(*(*[]uint64)(unsafe.Pointer(&b))) }

type mover interface{ move(s []uint64) }

type words struct{}

//lean:trusted
func (words) move(s []uint64) { move(s) }

//lean:trusted
func RepointMethod(m mover, b []*uint64) { m.move(*(*[]uint64)(unsafe.Pointer(&b))) }

// KeepLocal puts the address of b in q as a number, from a local variable.
//
//lean:trusted
func KeepLocal(b []byte, q *Q) {
	h := H{p: b}
	*(*uint64)(unsafe.Pointer(&q.b)) = *(*uint64)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(h.a[:])), 8))
}

// Pointer reads a pointer at an offset.
//
//lean:trusted
func Pointer(b []byte, i int) *uint64 {
	return *(**uint64)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), i))
}

// Address gives the address of a number at an offset.
//
//lean:trusted
func Address(b []byte, i int) *byte {
	return &*(*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), i))
}

type R struct {
	a  [1]uint64
	p  []byte
	in []uint64
}

//lean:trusted
func (r *R) shift() { move(r.in) }

// RepointCopy has p next to the array that in is a slice of.
//
//lean:trusted
func RepointCopy(r *R) {
	c := *r
	c.in = c.a[:]
	c.shift()
}
