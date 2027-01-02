// Package unseencode has functions that use the heap and run only function values that
// go2lean knows, and trusted functions that run others: these have no frame (issue
// #1151).
package unseencode

import (
	"slices"
	"sort"
	"strings"
	"sync"
)

type S struct{ f func(*P) int }

//lean:heap
type P struct{ n int }

var g int

func Set(v int) { g = v }

func each(xs []int, f func(int) int) int {
	s := 0
	for _, x := range xs {
		s += f(x)
	}
	return s
}

func inc(x int) int { return x + 1 }

func add(k int) func(int) int { return func(x int) int { return x + k } }

func same(f func(int) int) func(int) int { return f }

var double = func(x int) int { return 2 * x }

type I interface{ Do(p *P) int }

type D struct{ k int }

func (d D) Do(p *P) int { return d.k }

//lean:may_panic
//lean:ensures true
func literal(p *P) int { f := func(x int) int { return x + 1 }; n := p.n; return n + f(1) }

//lean:may_panic
//lean:ensures true
func toHelper(p *P, xs []int) int { n := p.n; return n + each(xs, func(x int) int { return x }) }

//lean:may_panic
//lean:ensures true
func named(p *P, xs []int) int { n := p.n; return n + each(xs, inc) }

//lean:may_panic
//lean:ensures true
func made(p *P) int { f := add(2); n := p.n; return n + f(1) }

//lean:may_panic
//lean:ensures true
func passed(p *P) int { f := same(inc); n := p.n; return n + f(1) }

//lean:may_panic
//lean:ensures true
func variable(p *P) int { n := p.n; return n + double(1) }

//lean:may_panic
//lean:ensures true
func library(p *P, xs []int) int {
	return p.n + slices.IndexFunc(xs, func(x int) bool { return x > 1 })
}

//lean:may_panic
//lean:ensures true
func notCalled(p *P, f func() int) bool { p.n = 1; return f == nil }

//lean:may_panic
//lean:ensures true
func noState(f func(*P) int, p *P) int { return f(p) }

//lean:may_panic
//lean:ensures true
func iface(p *P, i I) int { n := p.n; return n + i.Do(p) }

// The trusted functions have no frame.

//lean:trusted
//lean:ensures true
func tParam(p *P, f func(*P) int) int { _ = f(nil); return p.n }

//lean:trusted
//lean:ensures true
func tCaptured(p *P, f func() int) int { _ = f(); return p.n }

//lean:trusted
//lean:ensures true
func tField(p *P, s S) int { _ = s.f(nil); return p.n }

//lean:trusted
//lean:ensures true
func tHelper(p *P, f func(int) int) int { n := p.n; return n + each(nil, f) }

//lean:trusted
//lean:ensures true
func tOnce(p *P, f func()) int { var o sync.Once; o.Do(f); return p.n }

//lean:trusted
//lean:ensures true
func tAny(p *P, x any) int { x.(func())(); return p.n }

//lean:trusted
//lean:ensures true
func tSwitch(p *P, x any) int {
	switch f := x.(type) {
	case func():
		f()
	}
	return p.n
}

// tKnown keeps its frame.

//lean:trusted
//lean:ensures true
func tKnown(p *P, xs []int) int { n := p.n; return n + each(xs, inc) }

//lean:may_panic
//lean:ensures true
func caller(p *P) int { return tCaptured(p, nil) }

// callerField calls a trusted function that has no frame, so it has none.
//
//lean:may_panic
//lean:ensures true
func callerField(p *P, s S) int { return tField(p, s) }

// Generic functions with values that hold no function value, or only known ones.

func ident[T any](x T) T { return x }

func pick[T any](c bool, x, y T) T {
	if c {
		return x
	}
	return y
}

func first[T any](xs []T) T { return xs[0] }

type Box[T any] struct{ v T }

func (b Box[T]) Get() T { return b.v }

//lean:may_panic
//lean:ensures true
func genericInt(p *P) int {
	p.n = ident(3)
	return pick(true, p.n, 2) + first([]int{1}) + Box[int]{v: 1}.Get()
}

//lean:may_panic
//lean:ensures true
func genericLiteral(p *P) int { h := ident(func() int { return 1 }); return h() + p.n }

// The trusted functions below have no frame.

type byF struct {
	xs []int
	f  func(int, int) bool
}

func (b byF) Len() int           { return len(b.xs) }
func (b byF) Swap(i, j int)      {}
func (b byF) Less(i, j int) bool { return b.f(i, j) }

//lean:trusted
//lean:ensures true
func tGeneric(p *P, f func() int) int { return ident(f)() + p.n }

//lean:trusted
//lean:ensures true
func tGenericMethod(p *P, f func() int) int { return Box[func() int]{v: f}.Get()() + p.n }

//lean:trusted
//lean:ensures true
func tLibraryVariable(p *P, f func(rune) rune) int { h := strings.Map; _ = h(f, "a"); return p.n }

//lean:trusted
//lean:ensures true
func tMethodValue(p *P, f func()) int { var o sync.Once; do := o.Do; do(f); return p.n }

//lean:trusted
//lean:ensures true
func tMethodExpr(p *P, f func()) int { var o sync.Once; do := (*sync.Once).Do; do(&o, f); return p.n }

//lean:trusted
//lean:ensures true
func tInterface(p *P, f func(int, int) bool) int {
	var x sort.Interface = byF{nil, f}
	sort.Sort(x)
	return p.n
}

//lean:trusted
//lean:ensures true
func tRange(p *P, fs []func() int) int {
	for _, h := range fs {
		_ = h()
	}
	return p.n
}

//lean:trusted
//lean:ensures true
func tAddress(p *P, f func() int) int {
	h := func() int { return 1 }
	q := &h
	*q = f
	return h() + p.n
}
