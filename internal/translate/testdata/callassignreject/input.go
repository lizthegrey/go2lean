// Package callassignreject has calls that give a new value to a field that the caller has
// a second name for (callAssigns in callassign.go, issue #2051). Each method that is not
// exported writes through the field first, so that the name must be the place: go2lean
// keeps it only if the call leaves the field as it is. None of these calls does, or go2lean
// cannot know that it does. Without one guard of callAssigns, one of the errors is lost.
package callassignreject

import (
	"encoding/binary"
	"sort"
	"unsafe"
)

type C struct {
	n int
	b []int
}

type In struct{ c *C }

type PC *C

// M has its own type, because the model leaves out a map of pointers.
type M struct{ m map[int]*C }

type H struct {
	c   *C
	b   []int
	in  In
	pin *In
	arr [2]*C
	cs  []*C
	pp  **C
	pa  *[2]In
	n   int
}

// A trusted method: its contract is an axiom, so a call can give the field a new value.
//
//lean:trusted
func (h *H) trusted() {
	h.c.n = 1
}

//lean:may_panic
func (h *H) Trusted() int {
	c := h.c
	h.trusted()
	return c.n
}

// A trusted function that gets the struct as its second argument.
//
//lean:trusted
func trustedArg(k int, h *H) {
	h.c.n = k
}

//lean:may_panic
func TrustedArg(h *H) int {
	c := h.c
	trustedArg(1, h)
	return c.n
}

// The struct with the field in it gets a new value.
func (h *H) setIn() {
	h.in.c.n = 1
	h.in = In{c: &C{n: 5}}
}

//lean:may_panic
func (h *H) SetIn() int {
	c := h.in.c
	h.setIn()
	return c.n
}

func (h *H) setPin() {
	h.pin.c.n = 1
	*h.pin = In{c: &C{n: 5}}
}

//lean:may_panic
func (h *H) SetPin() int {
	c := h.pin.c
	h.setPin()
	return c.n
}

func (h *H) setAll() {
	h.b[0] = 1
	*h = H{b: []int{5}}
}

//lean:may_panic
func (h *H) SetAll() int {
	b := h.b
	h.setAll()
	return b[0]
}

// An array with the field in it gets a new value.
func (h *H) setArr() {
	h.pin.c.n = 1
	*h.pa = [2]In{{c: &C{n: 5}}} // h.pin can be &h.pa[0]
}

//lean:may_panic
func (h *H) SetArr() int {
	c := h.pin.c
	h.setArr()
	return c.n
}

// A generic function writes a place of its type parameter.
func zero[X any](p *X) {
	var z X
	*p = z
}

func (h *H) generic() {
	h.pin.c.n = 1
	zero(h.pin)
}

//lean:may_panic
func (h *H) Generic() int {
	c := h.pin.c
	h.generic()
	return c.n
}

// The caller gets the address of the field.
func (h *H) addr() **C {
	h.c.n = 1
	return &h.c
}

//lean:may_panic
func (h *H) Addr() int {
	c := h.c
	p := h.addr()
	*p = &C{n: 5}
	return c.n
}

// The builtin functions write elements.
func (h *H) copyCs() {
	h.cs[0].n = 1
	copy(h.cs, []*C{{n: 5}})
}

//lean:may_panic
func (h *H) Copy() int {
	c := h.cs[0]
	h.copyCs()
	return c.n
}

func (h *H) clearCs() {
	h.cs[0].n = 1
	clear(h.cs)
}

//lean:may_panic
func (h *H) Clear() int {
	c := h.cs[0]
	h.clearCs()
	return c.n
}

func (h *H) appendCs() {
	h.cs[0].n = 1
	_ = append(h.cs[:0], &C{n: 5})
}

//lean:may_panic
func (h *H) Append() int {
	c := h.cs[0]
	h.appendCs()
	return c.n
}

func (m *M) deleteM() {
	m.m[1].n = 1
	delete(m.m, 1)
}

//lean:may_panic
func (m *M) Delete() int {
	c := m.m[1]
	m.deleteM()
	return c.n
}

// The called code is not known.
func (h *H) funcValue(f func(h *H)) {
	h.c.n = 1
	f(h)
}

//lean:may_panic
func (h *H) FuncValue(f func(h *H)) int {
	c := h.c
	h.funcValue(f)
	return c.n
}

type setter interface{ set(h *H) }

type S struct{}

func (S) set(h *H) { h.c = &C{n: 5} }

func (h *H) iface(s setter) {
	h.c.n = 1
	s.set(h)
}

//lean:may_panic
func (h *H) Iface(s setter) int {
	c := h.c
	h.iface(s)
	return c.n
}

func (h *H) goStmt() {
	h.c.n = 1
	go h.goSet()
}

func (h *H) goSet() { h.n = 5 }

//lean:may_panic
func (h *H) GoStmt() int {
	c := h.c
	h.goStmt()
	return c.n
}

func (h *H) unsafe() {
	h.c.n = 1
	*(*uintptr)(unsafe.Pointer(h)) = 0
}

//lean:may_panic
func (h *H) Unsafe() int {
	c := h.c
	h.unsafe()
	return c.n
}

// The place has another name for the type of the pointer.
func (h *H) named() {
	(*h.pp).n = 1
	*(*PC)(h.pp) = &C{n: 5}
}

//lean:may_panic
func (h *H) Named() int {
	c := *h.pp
	h.named()
	return c.n
}

// A range statement writes the field.
func (h *H) rangeSet() {
	h.c.n = 1
	for _, h.c = range h.arr {
	}
}

//lean:may_panic
func (h *H) Range() int {
	c := h.c
	h.rangeSet()
	return c.n
}

// The call is in the statement that makes the name.
func (h *H) setC() int {
	h.c.n = 1
	h.c = &C{n: 5}
	return 1
}

//lean:may_panic
func (h *H) Split() int {
	c, k := h.c, h.setC()
	return c.n + k
}

// A variable of the package gets a new value, and j can be &gj.
type J struct{ c *C }

var gj J

func (j *J) setG() {
	j.c.n = 1
	gj = J{c: &C{n: 5}}
}

//lean:may_panic
func (j *J) Global() int {
	c := j.c
	j.setG()
	return c.n
}

// A function of a package that can have the struct from an earlier call.
func (h *H) library() {
	h.c.n = 1
	sort.Ints(nil)
}

//lean:may_panic
func (h *H) Library() int {
	c := h.c
	h.library()
	return c.n
}

// A method of an interface of a package that calls no code of the program by itself.
func (h *H) order(o binary.ByteOrder) {
	h.c.n = 1
	o.Uint16(nil)
}

//lean:may_panic
func (h *H) Order(o binary.ByteOrder) int {
	c := h.c
	h.order(o)
	return c.n
}

// A range over a function runs it.
func (h *H) rangeFunc(seq func(yield func(int) bool)) {
	h.c.n = 1
	for range seq {
	}
}

//lean:may_panic
func (h *H) RangeFunc(seq func(yield func(int) bool)) int {
	c := h.c
	h.rangeFunc(seq)
	return c.n
}

// A trusted function can get to the field through each of these parameters.

//lean:trusted
func rawSlice(cs []*C) {}

//lean:trusted
func rawMap(m map[int][]int) {}

//lean:trusted
func rawArray(a [1]*H) {}

type W struct{ h *H }

//lean:trusted
func rawStruct(w W) {}

//lean:trusted
func rawAny(x any) {}

func (h *H) viaSlice()              { h.c.n = 1; rawSlice(h.cs) }
func (h *H) viaMap(m map[int][]int) { h.b[0] = 1; rawMap(m) }
func (h *H) viaArray(a [1]*H)       { h.c.n = 1; rawArray(a) }
func (h *H) viaStruct(w W)          { h.c.n = 1; rawStruct(w) }
func (h *H) viaAny(x any)           { h.c.n = 1; rawAny(x) }

//lean:may_panic
func (h *H) Slice() int {
	c := h.c
	h.viaSlice()
	return c.n
}

//lean:may_panic
func (h *H) Map(m map[int][]int) int {
	b := h.b
	h.viaMap(m)
	return b[0]
}

//lean:may_panic
func (h *H) Array(a [1]*H) int {
	c := h.c
	h.viaArray(a)
	return c.n
}

//lean:may_panic
func (h *H) Struct(w W) int {
	c := h.c
	h.viaStruct(w)
	return c.n
}

//lean:may_panic
func (h *H) Any(x any) int {
	c := h.c
	h.viaAny(x)
	return c.n
}

// Node is a node, and x and y can be the same one: the write through a is one of y.kids.
//
//lean:heap
type Node struct {
	buf  []int
	kids []*Node
}

//lean:may_panic
func Kids(x, y *Node) int {
	b := y.kids[0].buf
	a := x.kids
	a[0] = &Node{buf: []int{5}}
	b[0] = 1
	return b[0]
}
