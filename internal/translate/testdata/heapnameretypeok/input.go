// Package heapnameretypeok has trusted functions that use unsafe or reflect on a
// //lean:heap node, and give no node another marked type (issue #1167).
package heapnameretypeok

import (
	"reflect"
	"unsafe"
)

//lean:heap
type P struct{ N int }

//lean:heap
type P3 struct{ N int }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func same(p *P) *P { return reflect.ValueOf(p).Interface().(*P) }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func field(p *P) int { return *(*int)(unsafe.Pointer(&p.N)) }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func other(p *P) *P3 { return &P3{p.N} }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func number(p *P) int { return int(reflect.ValueOf(p.N).Convert(reflect.TypeOf(0)).Int()) }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func round(p *P) *P { return *(**P)(unsafe.Pointer(&p)) }
