// Package trustedlostresultreject has //lean:trusted functions whose result has
// the memory of a parameter, through code that the shared pairs do not follow.
// A later write of one name is an error.
package trustedlostresultreject

import (
	"sync"
	"sync/atomic"
	"unsafe"
)

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func unsafely(b []byte, i int) *byte {
	return (*byte)(unsafe.Pointer(&b[i]))
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func Unsafely(b []byte, i int) byte {
	p := unsafely(b, i)
	b[i]++
	return *p
}

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byChannel(b []byte, i int) *byte {
	ch := make(chan *byte, 1)
	ch <- &b[i]
	return <-ch
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByChannel(b []byte, i int) byte {
	p := byChannel(b, i)
	b[i]++
	return *p
}

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func bySelect(b []byte, i int) *byte {
	ch := make(chan *byte, 1)
	ch <- &b[i]
	select {
	case p := <-ch:
		return p
	}
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func BySelect(b []byte, i int) byte {
	p := bySelect(b, i)
	b[i]++
	return *p
}

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byMap(b []byte, i int) *byte {
	var m sync.Map
	m.Store(0, &b[i])
	p, _ := m.Load(0)
	return p.(*byte)
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByMap(b []byte, i int) byte {
	p := byMap(b, i)
	b[i]++
	return *p
}

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byAtomic(b []byte, i int) *byte {
	var a atomic.Pointer[byte]
	a.Store(&b[i])
	return a.Load()
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByAtomic(b []byte, i int) byte {
	p := byAtomic(b, i)
	b[i]++
	return *p
}

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byLiteral(b []byte, i int) *byte {
	var p *byte
	func() { p = &b[i] }()
	return p
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByLiteral(b []byte, i int) byte {
	p := byLiteral(b, i)
	b[i]++
	return *p
}

// two gives two names of one place.
//
//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures r0 != nil && r1 != nil
func two(b []byte, i int) (r0, r1 *byte) {
	p := unsafe.Pointer(&b[i])
	return (*byte)(p), (*byte)(p)
}

//lean:requires 0 <= i && i < len(b)
func Two(b []byte, i int) byte {
	p, q := two(b, i)
	*p = 9
	return *q
}

// wrapped has a result of a trusted function.
func wrapped(b []byte, i int) *byte { return unsafely(b, i) }

//lean:requires 0 <= i && i < len(b)
func Wrapped(b []byte, i int) byte {
	p := wrapped(b, i)
	b[i]++
	return *p
}

type pair struct{ a, b *int }

// both gives two names of one new place.
//
//lean:trusted
//lean:ensures result.a != nil && result.b != nil
func both() pair {
	var r pair
	func() {
		r.a = new(int)
		r.b = r.a
	}()
	return r
}

//lean:ensures result == 9
func Both() int {
	r := both()
	*r.a = 9
	return *r.b
}
