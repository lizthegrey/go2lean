// Package heapunsafenodereject has trusted functions that write a package-level variable
// as a //lean:heap node, or keep a second name for plain memory (issue #1168).
package heapunsafenodereject

import (
	"reflect"
	"unsafe"
)

type Z struct{ N int }

//lean:heap
type P struct {
	N    int
	next *P
}

type W struct{ p *P }

var table = []int{1}

//lean:trusted
//lean:ensures true
func global() { (*P)(unsafe.Pointer(&table[0])).N = 40 }

//lean:may_panic
//lean:ensures result == 1
func F() int { global(); return table[0] }

//lean:trusted
//lean:ensures result != nil
func node(z *Z) *P { return (*P)(unsafe.Pointer(z)) }

//lean:trusted
//lean:ensures true
func reflected(z *Z) *P {
	return reflect.ValueOf(z).Convert(reflect.TypeOf((*P)(nil))).Interface().(*P)
}

//lean:trusted
//lean:ensures true
func set(z *Z) *P {
	var r *P
	reflect.ValueOf(&r).Elem().Set(reflect.ValueOf(z).Convert(reflect.TypeOf(r)))
	return r
}

//lean:trusted
//lean:ensures true
func inStruct(z *Z) W { return *(*W)(unsafe.Pointer(&z)) }

//lean:trusted
//lean:ensures true
func kept(z *Z, w *W) {
	w.p = reflect.ValueOf(z).Convert(reflect.TypeOf((*P)(nil))).Interface().(*P)
}

//lean:trusted
//lean:ensures true
func linked(z *Z, p *P) {
	p.next = reflect.ValueOf(z).Convert(reflect.TypeOf((*P)(nil))).Interface().(*P)
}
