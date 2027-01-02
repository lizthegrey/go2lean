// Package heapnamelost has trusted functions that give back the address of a place in a
// node through code that go2lean does not follow (issue #1095).
package heapnamelost

import (
	"bytes"
	"container/list"
	"context"
	"reflect"
	"slices"
	"sync"
	"sync/atomic"
	"unsafe"
)

type C struct{ v int }

func (c *C) me() func() *int { return func() *int { return &c.v } }

//lean:heap
type P struct {
	n int
	c C
	b [4]byte
}

type H struct{ q *int }

type bx struct{ q *int }

func (b bx) get() *int { return b.q }

type I interface{ get() *int }

type fs struct{ f func() *int }

//lean:trusted
//lean:requires p != nil
//lean:ensures result.q != nil && *result.q == old(p.n)
func T(p *P) H { x := &p.n; f := func() *int { return x }; return H{f()} }

//lean:ensures result == 1
func G() int { p := &P{n: 1}; h := T(p); p.n = 40; return *h.q }

//lean:trusted
//lean:ensures true
func literal(p *P) H { x := &p.n; return H{func() *int { return x }()} }

//lean:trusted
//lean:ensures true
func field(p *P) H { x := &p.n; s := fs{func() *int { return x }}; return H{s.f()} }

//lean:trusted
//lean:ensures true
func methodExpr(p *P) H { return H{bx.get(bx{&p.n})} }

//lean:trusted
//lean:ensures true
func iface(p *P) H { var i I = bx{&p.n}; return H{i.get()} }

//lean:trusted
//lean:ensures true
func container(p *P) H { l := list.New(); l.PushBack(&p.n); return H{l.Front().Value.(*int)} }

//lean:trusted
//lean:ensures true
func once(p *P) H { x := &p.n; return H{sync.OnceValue(func() *int { return x })()} }

type gen[X any] struct{ v X }

func (g *gen[X]) put(v X) { g.v = v }

func (g *gen[X]) get2() X { return g.v }

//lean:trusted
//lean:ensures true
func generic(p *P) H { var g gen[*int]; g.put(&p.n); return H{g.get2()} }

//lean:trusted
//lean:ensures true
func inner(p *P) H { return H{p.c.me()()} }

//lean:trusted
//lean:ensures true
func byParam(p *P, f func(*P) H) H { return f(p) }

//lean:trusted
//lean:ensures true
func channel(p *P) H { c := make(chan *int, 1); c <- &p.n; return H{<-c} }

//lean:trusted
//lean:ensures true
func syncMap(p *P) H { var m sync.Map; m.Store(1, &p.n); v, _ := m.Load(1); return H{v.(*int)} }

//lean:trusted
//lean:ensures true
func atomicPointer(p *P) H { var a atomic.Pointer[int]; a.Store(&p.n); return H{a.Load()} }

//lean:trusted
//lean:ensures true
func ctx(p *P) H { c := context.WithValue(context.Background(), 1, &p.n); return H{c.Value(1).(*int)} }

//lean:trusted
//lean:ensures true
func recovered(p *P) (h H) { defer func() { h.q = recover().(*int) }(); panic(&p.n) }

//lean:trusted
//lean:ensures true
func iterator(p *P) H { return H{slices.Collect(slices.Values([]*int{&p.n}))[0]} }

//lean:trusted
//lean:ensures true
func bytesOf(p *P) []byte { return unsafe.Slice((*byte)(unsafe.Pointer(p)), 1) }

type rd struct{ p *P }

func (x rd) read() int { return x.p.n }

type lazy struct{ f func() int }

//lean:trusted
//lean:ensures true
func methodValue(p *P) lazy { return lazy{rd{p}.read} }

func swap(a *int, b **int) { *b = a }

//lean:trusted
//lean:ensures true
func mapKey(p *P) H {
	m := map[*int]int{&p.n: 1}
	m[&p.n] = 2
	for k := range m {
		return H{k}
	}
	return H{}
}

//lean:trusted
//lean:ensures true
func mapKeyOnly(p *P) H {
	m := map[*int]int{}
	m[&p.n] = 1
	for k := range m {
		return H{k}
	}
	return H{}
}

//lean:trusted
//lean:ensures true
func str(p *P) string { x := &p.b[0]; s := unsafe.String(x, 3); return s }

//lean:trusted
//lean:ensures true
func reader(p *P) *bytes.Reader { r := new(bytes.Reader); r.Reset(p.b[:]); return r }

//lean:trusted
//lean:ensures true
func reflectValue(p *P) H {
	f := reflect.ValueOf
	return H{f(p).Elem().Field(0).Addr().Interface().(*int)}
}

//lean:trusted
//lean:ensures true
func header(p *P) H { x := rd{p}; return H{*(**int)(unsafe.Pointer(&x))} }

//lean:trusted
//lean:ensures true
func swapped(p *P) H { var r *int; swap(&p.n, &r); return H{r} }

//lean:trusted
//lean:ensures true
func addrOfVar(p *P) H { x := &p.n; y := &x; return H{*y} }

//lean:trusted
//lean:ensures true
func goroutine(p *P) H {
	c := make(chan bool)
	x := &p.n
	go func() { *x = 5; c <- true }()
	<-c
	return H{}
}

//lean:trusted
//lean:ensures true
func intoParam(p *P, f func(*int)) { f(&p.n) }

//lean:trusted
//lean:ensures true
func sliceOfNode(p *P) H { x := unsafe.Slice(p, 1); return H{&x[0].n} }

//lean:trusted
//lean:ensures true
func hookOf(p *P, f func() func(*P) H) H { return f()(p) }

//lean:trusted
//lean:ensures true
func arithmetic(p *P) H { x := uintptr(unsafe.Pointer(&p.n)) + 8; return H{(*int)(unsafe.Pointer(x))} }

//lean:trusted
//lean:ensures true
func typeSwitch(p *P) H {
	switch x := any(&p.n).(type) {
	case *int:
		return H{x}
	}
	return H{}
}

//lean:trusted
//lean:ensures true
func appended(p *P) []byte { x := append(p.b[:0], 1); return x }

//lean:trusted
//lean:ensures true
func declared(p *P) H { var x = &p.n; return H{x} }

//lean:trusted
//lean:ensures true
func compacted(p *P) []byte { return slices.Compact(p.b[:]) }

func (c *C) add() { c.v++ }

//lean:trusted
//lean:ensures true
func goMethod(p *P) H { go p.c.add(); return H{} }

//lean:trusted
//lean:ensures true
func toNode(p *P) *P { return (*P)(unsafe.Pointer(&p.n)) }

//lean:trusted
//lean:ensures true
func twoVars(p *P) H {
	x := any(&p.c)
	y := x
	x = y
	y = &p.n
	x = y
	return H{x.(*int)}
}
