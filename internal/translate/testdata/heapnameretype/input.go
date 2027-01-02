// Package heapnameretype has trusted functions that give a //lean:heap node a second name
// of another marked type, which has a store of its own (issue #1167).
package heapnameretype

import (
	"reflect"
	"unsafe"
)

//lean:heap
type P struct{ N int }

//lean:heap
type P3 struct{ N int }

type W struct{ p *P }

type W3 struct{ p *P3 }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func pointer(p *P) *P3 { return *(**P3)(unsafe.Pointer(&p)) }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func inStruct(p *P) W3 { return *(*W3)(unsafe.Pointer(&W{p})) }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func inBody(p *P) { (*(**P3)(unsafe.Pointer(&p))).N = 40 }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func convert(p *P) *P3 {
	return reflect.ValueOf(p).Convert(reflect.TypeOf((*P3)(nil))).Interface().(*P3)
}

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func method(p *P) *P3 {
	f := reflect.ValueOf(p).Convert
	return f(reflect.TypeOf((*P3)(nil))).Interface().(*P3)
}

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func newAt(p *P) *P3 {
	return reflect.NewAt(reflect.TypeOf(P3{}), reflect.ValueOf(p).UnsafePointer()).Interface().(*P3)
}
