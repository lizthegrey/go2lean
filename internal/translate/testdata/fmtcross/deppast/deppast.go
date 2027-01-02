// Package deppast has functions that read with unsafe near the value that a pointer points to
// (issue #1674).
package deppast

import "unsafe"

func Rd(p *int) int { return *(*int)(unsafe.Add(unsafe.Pointer(p), 24)) }

func Get(p *int, i int) int { return *(*int)(unsafe.Add(unsafe.Pointer(p), i)) }

func Own(p *int) int { return *(*int)(unsafe.Pointer(p)) }

func Byte(p *byte, i int) byte { return *(*byte)(unsafe.Add(unsafe.Pointer(p), i)) }

func Deep(p *int) int { return Rd(p) }

func Slice(p *int) int { return unsafe.Slice(p, 4)[3] }

func SliceN(p *int, n int) int { return unsafe.Slice(p, n)[n-1] }

func Arr(p *int) int { return (*[4]int)(unsafe.Pointer(p))[3] }

func Two(p *int) int { return unsafe.Slice(p, 2)[1] }

func One(p *int) int { return unsafe.Slice(p, 1)[0] }

func Before(p *int) int { return *(*int)(unsafe.Add(unsafe.Pointer(p), -8)) }

func Low(p *int) byte { q := unsafe.Pointer(p); return *(*byte)(unsafe.Add(q, 7)) }

func Other(p, q *int) int { return *p + *(*int)(unsafe.Add(unsafe.Pointer(q), 24)) }

func RdT[T any](p *T) int { return *(*int)(unsafe.Add(unsafe.Pointer(p), 24)) }

// X has a pointer.
type X struct{ P *int }

func RdX(x X) int { p := x.P; return *(*int)(unsafe.Add(unsafe.Pointer(p), 24)) }

func RdPX(x *X) int { return *(*int)(unsafe.Add(unsafe.Pointer(x.P), 24)) }

func RdVar(x ...*int) int { p := x[0]; return *(*int)(unsafe.Add(unsafe.Pointer(p), 24)) }

func RdRange(xs []*int) (n int) {
	for _, p := range xs {
		n += *(*int)(unsafe.Add(unsafe.Pointer(p), 24))
	}
	return n
}

func RdAny(x any) int { p := x.(*int); return *(*int)(unsafe.Add(unsafe.Pointer(p), 24)) }

type h struct{ p *int }

func (x h) rd() int { p := x.p; return *(*int)(unsafe.Add(unsafe.Pointer(p), 24)) }

func RdH(q *int) int { return h{q}.rd() }

func RdSet(q *int) int { var x h; x.p = q; return *(*int)(unsafe.Add(unsafe.Pointer(x.p), 24)) }

func RdArr(x [1]*int) int { return *(*int)(unsafe.Add(unsafe.Pointer(x[0]), 24)) }

func RdPP(x **int) int { return *(*int)(unsafe.Add(unsafe.Pointer(*x), 24)) }

func RdLit(p *int) int {
	return func(q *int) int { return *(*int)(unsafe.Add(unsafe.Pointer(q), 24)) }(p)
}

// Sum reads the bytes of a slice, and Text those of a string.
func Sum(b []byte, i int) byte { return *(*byte)(unsafe.Add(unsafe.Pointer(&b[0]), i)) }

func Text(s string, p *int) byte { return unsafe.Slice(unsafe.StringData(s), len(s))[*p] }

// SameT reads all of the value.
func SameT[T any](p *T) T { return *(*T)(unsafe.Pointer(p)) }

// Put only writes past the value.
func Put(p *int) { *(*int)(unsafe.Add(unsafe.Pointer(p), 24)) = 5 }

// Add reads there too.
func Add(p *int) { *(*int)(unsafe.Add(unsafe.Pointer(p), 24)) += 5 }

// RdCore has a type parameter that is a pointer.
func RdCore[P ~*int](p P) int { return *(*int)(unsafe.Add(unsafe.Pointer(p), 24)) }

// Nth reads the elements of a slice of pointers.
func Nth(xs []*int, i int) int {
	return **(**int)(unsafe.Add(unsafe.Pointer(&xs[0]), i*8))
}

// Label has a string next to a pointer.
type Label struct {
	P *int
	S string
}

// Head reads the bytes of the string.
func Head(l Label) byte { return unsafe.Slice(unsafe.StringData(l.S), len(l.S))[*l.P] }
