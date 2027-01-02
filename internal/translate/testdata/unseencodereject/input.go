// Package unseencodereject has functions that use the heap or a variable that changes, and
// that can run a function value that go2lean does not see: it can write the state
// (issue #1151).
package unseencodereject

import (
	"bufio"
	"reflect"
	"slices"
	"strings"
)

type S struct{ f func(*P) int }

//lean:heap
type P struct{ n int }

var g int

// Set lets a caller in another package write g.
func Set(v int) { g = v }

func ap(f func() int) int { return f() }

func ap2(f func() int) int { return ap(f) }

func apS(s S) int { return s.f(nil) }

func id(f func() int) func() int { return f }

func wrap(f func() int) func() int { return func() int { return f() } }

func all(fs ...func() int) int { return fs[0]() }

type D struct{ h func() int }

func (d D) Do() int { return d.h() }

type I interface{ Do() int }

//lean:may_panic
//lean:ensures true
func param(p *P, f func(*P) int) int { _ = f(p); return p.n }

//lean:may_panic
//lean:ensures true
func captured(p *P, f func() int) int { _ = f(); return p.n }

//lean:may_panic
//lean:ensures true
func state(f func() int) int { a := g; _ = f(); return g - a }

//lean:may_panic
//lean:ensures true
func field(p *P, s S) int { _ = s.f(p); return p.n }

//lean:may_panic
//lean:ensures true
func elem(p *P, fs []func(*P) int) int { _ = fs[0](p); return p.n }

//lean:may_panic
//lean:ensures true
func mapElem(p *P, fs map[int]func(*P) int) int { _ = fs[0](p); return p.n }

//lean:may_panic
//lean:ensures true
func generic[T any](p *P, f func(T) int, v T) int { _ = f(v); return p.n }

//lean:may_panic
//lean:ensures true
func helper(p *P, f func() int) int { _ = ap(f); return p.n }

//lean:may_panic
//lean:ensures true
func helper2(p *P, f func() int) int { _ = ap2(f); return p.n }

//lean:may_panic
//lean:ensures true
func helperField(p *P, s S) int { _ = apS(s); return p.n }

//lean:may_panic
//lean:ensures true
func variadic(p *P, f func() int) int { _ = all(f); return p.n }

//lean:may_panic
//lean:ensures true
func spread(p *P, fs []func() int) int { _ = all(fs...); return p.n }

//lean:may_panic
//lean:ensures true
func local(p *P, f func() int) int { h := f; _ = h(); return p.n }

//lean:may_panic
//lean:ensures true
func branch(p *P, f func() int, b bool) int {
	h := func() int { return 1 }
	if b {
		h = f
	}
	_ = h()
	return p.n
}

//lean:may_panic
//lean:ensures true
func result(p *P, f func() int) int { h := id(f); _ = h(); return p.n }

//lean:may_panic
//lean:ensures true
func wrapped(p *P, f func() int) int { h := wrap(f); _ = h(); return p.n }

//lean:may_panic
//lean:ensures true
func inLiteral(p *P, f func() int) int { h := func() int { return f() }; _ = h(); return p.n }

//lean:may_panic
//lean:ensures true
func twice(p *P, f func() func() int) int { _ = f()(); return p.n }

//lean:may_panic
//lean:ensures true
func library(p *P, xs []int, f func(int) bool) int { return p.n + slices.IndexFunc(xs, f) }

//lean:may_panic
//lean:ensures true
func method(p *P, d D) int { _ = d.Do(); return p.n }

//lean:may_panic
//lean:ensures true
func iface(p *P, i I) int { _ = i.Do(); return p.n }

//lean:may_panic
//lean:ensures true
func methodValue(p *P, d D) int { m := d.Do; _ = m(); return p.n }

//lean:may_panic
//lean:ensures true
func methodExpr(p *P, d D) int { _ = D.Do(d); return p.n }

//lean:may_panic
//lean:ensures true
func asValue(p *P) int { h := ap; _ = h(func() int { return 1 }); return p.n }

//lean:trusted
//lean:ensures true
func outside(s S) int { return s.f(nil) }

// trustedCall calls a trusted function that does not use the state itself.
//
//lean:may_panic
//lean:ensures true
func trustedCall(p *P, s S) int { _ = outside(s); return p.n }

type W struct{ s *bufio.Scanner }

// scanParam gets the scanner: its split function is not known.
//
//lean:may_panic
//lean:ensures true
func scanParam(p *P, s *bufio.Scanner) int { _ = s.Scan(); return p.n }

//lean:may_panic
//lean:ensures true
func scanField(p *P, w W) int { _ = w.s.Scan(); return p.n }

//lean:may_panic
//lean:ensures true
func scanSplit(p *P, f func() int) int {
	s := bufio.NewScanner(strings.NewReader("a"))
	s.Split(func(d []byte, end bool) (int, []byte, error) { return f(), nil, nil })
	_ = s.Scan()
	return p.n
}

func reset(s *bufio.Scanner) {}

//lean:may_panic
//lean:ensures true
func scanGiven(p *P) int {
	s := bufio.NewScanner(strings.NewReader("a"))
	reset(s)
	_ = s.Scan()
	return p.n
}

// The trusted functions below give the node away too: the function value or reflect can
// keep the address of a place in it (issue #1095).

//lean:trusted
//lean:ensures true
func tParam(p *P, f func(*P) int) int { _ = f(p); return p.n }

//lean:trusted
//lean:ensures true
func tField(p *P, s S) int { _ = s.f(p); return p.n }

//lean:trusted
//lean:ensures true
func tReflect(p *P, f func()) int { x := any(f); reflect.ValueOf(x).Call(nil); return p.n }

// Function values in values of a type parameter.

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
func genericResult(p *P, f func() int) int { h := ident(f); _ = h(); return p.n }

//lean:may_panic
//lean:ensures true
func genericState(f func() int) int { a := g; h := ident(f); _ = h(); return g - a }

//lean:may_panic
//lean:ensures true
func genericPick(p *P, c bool, f func() int) int {
	h := pick(c, func() int { return 1 }, f)
	_ = h()
	return p.n
}

//lean:may_panic
//lean:ensures true
func genericMethod(p *P, f func() int) int { _ = Box[func() int]{v: f}.Get()(); return p.n }

//lean:may_panic
//lean:ensures true
func genericStruct(p *P, s S) int { t := ident(s); _ = t.f(nil); return p.n }

// late1 is declared before the function that runs its parameter.
func late1(f func() int) int { return late2(f) }

func late2(f func() int) int { return f() }

//lean:may_panic
//lean:ensures true
func late(p *P, f func() int) int { _ = late1(f); return p.n }

//lean:may_panic
//lean:ensures true
func secondVariadic(p *P, f func() int) int { _ = all(func() int { return 1 }, f); return p.n }

//lean:may_panic
//lean:ensures true
func libraryVariable(p *P, xs []int, f func(int) bool) int {
	return p.n + runIndex(slices.IndexFunc[[]int], xs, f)
}

func runIndex(index func([]int, func(int) bool) int, xs []int, f func(int) bool) int {
	return index(xs, f)
}

//lean:ensures true
func rangeValue(p *P, fs []func() int) int {
	for _, h := range fs {
		_ = h()
	}
	return p.n
}
