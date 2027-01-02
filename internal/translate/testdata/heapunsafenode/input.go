// Package heapunsafenode has trusted functions that write plain memory as a
// //lean:heap node, through unsafe: the memory of the argument is new after the call
// (issue #1168).
package heapunsafenode

import "unsafe"

type Z struct{ N int }

//lean:heap
type P struct{ N int }

type W struct{ p *P }

//lean:trusted
//lean:ensures true
func direct(z *Z) { (*P)(unsafe.Pointer(z)).N = 40 }

//lean:trusted
//lean:ensures true
func number(x *int) { p := (*P)(unsafe.Pointer(x)); p.N = 40 }

//lean:trusted
//lean:ensures len(xs) == old(len(xs))
func element(xs []int) { unsafe.Slice((*P)(unsafe.Pointer(&xs[0])), 1)[0].N = 40 }

//lean:trusted
//lean:ensures true
func inStruct(z *Z) { (*W)(unsafe.Pointer(&z)).p.N = 40 }

// same reads its own types only, so z is the same after it.
//
//lean:trusted
//lean:ensures true
func same(z *Z, p *P) int { return z.N + *(*int)(unsafe.Pointer(&p.N)) }

//lean:may_panic
func F(z *Z, x *int, xs []int, p *P) int {
	direct(z)
	number(x)
	element(xs)
	inStruct(z)
	return z.N + *x + xs[0] + same(z, p)
}
