// Package trustedlostresultreject has //lean:trusted functions whose result has
// the memory of a parameter, through code that the shared pairs do not follow.
// A later write of one name is an error.
package trustedlostresultreject

import (
	"cmp"
	"maps"
	"slices"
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

// byMethodValue calls a method value.
//
//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byMethodValue(b []byte, i int) *byte {
	var m sync.Map
	st := m.Store
	st(0, &b[i])
	p, _ := m.Load(0)
	return p.(*byte)
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByMethodValue(b []byte, i int) byte {
	p := byMethodValue(b, i)
	b[i]++
	return *p
}

// byMethodExpr calls a method expression.
//
//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byMethodExpr(b []byte, i int) *byte {
	var a atomic.Pointer[byte]
	(*atomic.Pointer[byte]).Store(&a, &b[i])
	return a.Load()
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByMethodExpr(b []byte, i int) byte {
	p := byMethodExpr(b, i)
	b[i]++
	return *p
}

type storer interface{ Store(p *byte) }

// byInterface calls a method of the library through an interface.
//
//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byInterface(b []byte, i int) *byte {
	var a atomic.Pointer[byte]
	var s storer = &a
	s.Store(&b[i])
	return a.Load()
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByInterface(b []byte, i int) byte {
	p := byInterface(b, i)
	b[i]++
	return *p
}

func put(s storer, p *byte) { s.Store(p) }

// byHelper does so in a function that it calls.
//
//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byHelper(b []byte, i int) *byte {
	var a atomic.Pointer[byte]
	put(&a, &b[i])
	return a.Load()
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByHelper(b []byte, i int) byte {
	p := byHelper(b, i)
	b[i]++
	return *p
}

// byIterator has the memory in an iterator (issue #1261).
//
//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byIterator(b []byte, i int) *byte {
	for _, p := range slices.Collect(maps.Values(map[int]*byte{0: &b[i]})) {
		return p
	}
	return nil
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByIterator(b []byte, i int) byte {
	p := byIterator(b, i)
	b[i]++
	return *p
}

// byDefer copies the address after the return statement.
//
//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && len(r) == 1 && r[0] != nil && *r[0] == b[i]
func byDefer(b []byte, i int) (r []*byte) {
	r = make([]*byte, 1)
	q := make([]*byte, 1)
	defer copy(r, q)
	q[0] = &b[i]
	return r
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByDefer(b []byte, i int) byte {
	r := byDefer(b, i)
	p := r[0]
	b[i]++
	return *p
}

// twoNew gives two names of one new slice.
//
//lean:trusted
//lean:ensures len(r0) == 1 && len(r1) == 1 && r1[0] == 0
func twoNew() (r0, r1 []byte) {
	func() {
		r0 = make([]byte, 1)
		r1 = r0
	}()
	return r0, r1
}

//lean:ensures result == 0
func TwoNew() byte {
	r0, r1 := twoNew()
	r0[0] = 9
	return r1[0]
}

type names struct{ p, q []byte }
type names1 struct{ d names }
type names2 struct{ c names1 }
type names3 struct{ b names2 }

// deep has two names of one slice, more than three fields down.
//
//lean:trusted
//lean:ensures len(r.b.c.d.p) == 1 && len(r.b.c.d.q) == 1 && r.b.c.d.p[0] == 0 && r.b.c.d.q[0] == 0
func deep() (r names3) {
	func() {
		x := make([]byte, 1)
		r = names3{names2{names1{names{x, x}}}}
	}()
	return r
}

//lean:ensures result == 0
func Deep() byte {
	r := deep()
	r.b.c.d.p[0] = 9
	return r.b.c.d.q[0]
}

type node struct{ p []byte }
type node1 struct{ n *node }
type node2 struct{ c node1 }
type node3 struct {
	b node2
	q []byte
}

// deepPtr has one name behind a pointer three fields down, and one at the top.
//
//lean:trusted
//lean:ensures r.b.c.n != nil && len(r.b.c.n.p) == 1 && len(r.q) == 1 && r.q[0] == 0
func deepPtr() (r node3) {
	func() {
		x := make([]byte, 1)
		r = node3{node2{node1{&node{x}}}, x}
	}()
	return r
}

//lean:ensures result == 0
func DeepPtr() byte {
	r := deepPtr()
	r.b.c.n.p[0] = 9
	return r.q[0]
}

// generic has two names of one slice in a result of type T.
//
//lean:trusted
func generic[T any]() (r T) {
	func() {
		if p, ok := any(&r).(*names); ok {
			x := make([]byte, 1)
			*p = names{x, x}
		}
	}()
	return r
}

//lean:ensures result == 0
func Generic() byte {
	r := generic[names]()
	if len(r.p) == 0 || len(r.q) == 0 || r.q[0] != 0 {
		return 0
	}
	r.p[0] = 9
	return r.q[0]
}

func same(p *byte) *byte { return p }

// byPointer has the pointer through a helper of the package (issue #1266).
//
//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byPointer(b []byte, i int) *byte { return same(&b[i]) }

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByPointer(b []byte, i int) byte {
	p := byPointer(b, i)
	b[i]++
	return *p
}

type holder struct{ p *byte }

func held(h holder) *byte { return h.p }

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byField(b []byte, i int) *byte { return held(holder{&b[i]}) }

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByField(b []byte, i int) byte {
	p := byField(b, i)
	b[i]++
	return *p
}

// byOr has it from the library, which gives one of its arguments.
//
//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byOr(b []byte, i int) *byte {
	p := cmp.Or(&b[i], nil)
	return p
}

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByOr(b []byte, i int) byte {
	p := byOr(b, i)
	b[i]++
	return *p
}

// twoOr has two names of one element in its results.
//
//lean:trusted
//lean:ensures len(r0) == 1 && r1 != nil && *r1 == 0
func twoOr() (r0 []byte, r1 *byte) {
	r0 = make([]byte, 1)
	p := cmp.Or(&r0[0], nil)
	return r0, p
}

//lean:ensures result == 0
func TwoOr() byte {
	r0, r1 := twoOr()
	r0[0] = 9
	return *r1
}

// orTwo has the slice from the library, in a variable, and a pointer to its
// element.
//
//lean:trusted
//lean:ensures len(r0) == 1 && r1 != nil && r0[0] == 0
func orTwo() (r0 []byte, r1 *byte) {
	b := make([]byte, 1)
	x := *cmp.Or(&b, nil)
	r1 = &b[0]
	return x, r1
}

//lean:ensures result == 0
func OrTwo() byte {
	r0, r1 := orTwo()
	*r1 = 9
	return r0[0]
}

type count struct{ n int }

// orPart has the struct from the library, and a pointer to its field.
//
//lean:trusted
//lean:ensures r0 != nil && r1 != nil && r0.n == 0
func orPart() (r0 *count, r1 *int) {
	x := &count{}
	return cmp.Or(x, nil), &x.n
}

//lean:ensures result == 0
func OrPart() int {
	r0, r1 := orPart()
	*r1 = 9
	return r0.n
}

// orVar has it in a variable.
//
//lean:trusted
//lean:ensures r0 != nil && r1 != nil && r0.n == 0
func orVar() (r0 *count, r1 *int) {
	x := &count{}
	r0 = cmp.Or(x, nil)
	return r0, &x.n
}

//lean:ensures result == 0
func OrVar() int {
	r0, r1 := orVar()
	*r1 = 9
	return r0.n
}

// byOrSame has the pointer from the library, through a helper.
//
//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures b[i] == old(b)[i] && result != nil && *result == b[i]
func byOrSame(b []byte, i int) *byte { return same(cmp.Or(&b[i], nil)) }

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func ByOrSame(b []byte, i int) byte {
	p := byOrSame(b, i)
	b[i]++
	return *p
}

// orLater takes the pointer to the field after the library gave the struct.
//
//lean:trusted
//lean:ensures r0 != nil && r1 != nil && r1.n == 0
func orLater() (r0 *int, r1 *count) {
	x := &count{}
	r1 = cmp.Or(x, nil)
	r0 = &x.n
	return
}

//lean:ensures result == 0
func OrLater() int {
	r0, r1 := orLater()
	*r0 = 9
	return r1.n
}

// swapGive swaps its parameters, so its result is the second one (issue #963).
func swapGive(p, q *byte) *byte { p, q = q, p; return p }

//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures len(b) == len(old(b)) && b[i] == old(b)[i] && result != nil && *result == b[i]
func elemOf(b []byte, i int) *byte { return swapGive(nil, &b[i]) }

//lean:requires 0 <= i && i < len(b)
//lean:ensures result == old(b)[i]
func SwapHelper(b []byte, i int) byte {
	p := elemOf(b, i)
	b[i]++
	return *p
}
