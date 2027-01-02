// Package heapnametrustedreject has trusted functions that give back the address of a place in a node: the
// model has a copy (issue #1095).
package heapnametrustedreject

import (
	"maps"
	"reflect"
	"slices"
	"unsafe"
)

type C struct{ v int }

func (c *C) me() *C { return c }

//lean:heap
type P struct {
	n int
	c C
	a [3]int
}

type box struct{ q *int }

func (b *box) Error() string { return "" }

func id(x *int) *int { return x }

func h(p *P) *int { return &p.n }

//lean:trusted
//lean:ensures true
func t1(p *P) *int { q := &p.n; return q }

//lean:trusted
//lean:ensures true
func t2(p *P) []int { return p.a[:] }

//lean:trusted
//lean:ensures true
func t3(p *P) *C { return p.c.me() }

//lean:trusted
//lean:ensures true
func t4(p *P) box { return box{&p.n} }

//lean:trusted
//lean:ensures true
func t5(p *P) (r *int) { r = &p.n; return }

//lean:trusted
//lean:ensures true
func t6(p *P) *C { return &p.c }

//lean:trusted
//lean:ensures true
func t7(p *P) *int { return h(p) }

//lean:trusted
//lean:ensures true
func t8(p *P, b *box) { b.q = &p.n }

//lean:trusted
//lean:ensures true
func t9(p *P) *int { return id(&p.n) }

//lean:trusted
//lean:ensures true
func t10(p *P) error { return &box{&p.n} }

//lean:trusted
//lean:ensures true
func t11(p *P) { x := &p.n; go func() { *x = 5 }() }

// A copy of a node has the memory of its slices and maps.

//lean:heap
type N struct {
	n  int
	xs []int
	m  map[string]int
}

//lean:trusted
//lean:requires p != nil && len(p.xs) > 0
//lean:ensures len(p.xs) > 0 && result != nil && *result == p.xs[0] && p.xs[0] == old(p.xs[0])
func c1(p *N) *int { v := *p; return &v.xs[0] }

//lean:requires p != nil && len(p.xs) > 0 && p.xs[0] == 1
//lean:ensures result == 1
func G(p *N) int { q := c1(p); p.xs[0] = 40; return *q }

//lean:trusted
//lean:ensures true
func c2(p *N) []int { return (*p).xs }

//lean:trusted
//lean:ensures true
func Clone(p *N) *N { c := *p; return &c }

//lean:trusted
//lean:ensures true
func c3(p *N) []int { v := *p; return v.xs }

//lean:trusted
//lean:ensures true
func c4(p *N) *int { v := *p; x := v.xs; return &x[0] }

//lean:trusted
//lean:ensures true
func c5(p *N) []int { vs := []N{*p}; return vs[0].xs }

//lean:trusted
//lean:ensures true
func c6(p *N) map[string]int { return (*p).m }

func deref[T any](x *T) T { return *x }

//lean:trusted
//lean:ensures true
func c7(p *N) []int { return deref(p).xs }

func (p N) val() []int { return p.xs }

//lean:trusted
//lean:ensures true
func c8(p *N) []int { return p.val() }

//lean:trusted
//lean:ensures true
func c9(p *N) []int { f := (*N).val; return f(p) }

// go2lean does not follow a value through the code below.

//lean:trusted
//lean:ensures true
func l1(p *N) []*int { return slices.Collect(slices.Values([]*int{&p.n})) }

//lean:trusted
//lean:ensures true
func l2(p *N) []*int { m := map[int]*int{1: &p.n}; return slices.Collect(maps.Values(m)) }

//lean:trusted
//lean:ensures true
func l3(p *N) []*int { return slices.AppendSeq([]*int(nil), slices.Values([]*int{&p.n})) }

//lean:trusted
//lean:ensures true
func l4(p *N) (r *int) { defer func() { r = recover().(*int) }(); panic(&p.n) }

func caught(p *N) (r *int) { defer func() { r = recover().(*int) }(); panic(&p.n) }

//lean:trusted
//lean:ensures true
func l5(p *N) *int { return caught(p) }

//lean:trusted
//lean:ensures true
func l6(p *N) []int { return unsafe.Slice(&p.n, 1) }

//lean:trusted
//lean:ensures true
func l7(p *N) *int { return (*int)(unsafe.Pointer(p)) }

//lean:trusted
//lean:ensures true
func l8(p *N) *int { return reflect.ValueOf(p).Elem().Field(0).Addr().Interface().(*int) }

//lean:trusted
//lean:ensures true
func l9(p *N) *int { var h struct{ *N }; h.N = p; return &h.n }

//lean:trusted
//lean:ensures true
func l10(p *N) *int { type other N; return &(*other)(p).n }

//lean:trusted
//lean:ensures true
func l11(p *N, b *box) { b.q = (*int)(unsafe.Pointer(p)) }

//lean:trusted
//lean:ensures true
func l12(p *P) error { x := &p.n; f := func() *int { return x }; return &box{f()} }
