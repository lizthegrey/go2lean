// Package omittedfieldreject has each place where Go can see a field that the model of its
// struct leaves out (issue #1789): each is an error.
package omittedfieldreject

import (
	"errors"
	"fmt"
	"io"
	"slices"
	"sort"
)

type S struct {
	N int
	w io.Writer
}

type In struct{ V S }

// By name.

func Read(s S) bool           { return s.w == nil }
func ReadIn(x In) bool        { return x.V.w == nil }
func Write(s *S)              { s.w = nil }
func Address(s *S) *io.Writer { return &s.w }
func Key() S                  { return S{w: nil} }
func NoKeys() S               { return S{1, nil} }

// Comparisons.

func Equal(s, t S) bool    { return s == t }
func EqualIn(s, t In) bool { return s != t }
func Switch(s, t S) bool {
	switch s {
	case t:
		return true
	}
	return false
}
func MapKey(m map[S]int) int   { return len(m) }
func Comparable(s, t S) bool   { return same(s, t) }
func Contains(l []S, s S) bool { return slices.Contains(l, s) }

func same[T comparable](x, y T) bool { return x == y }

// Interfaces.

func ToAny(s S) any               { return s }
func PointerToAny(s *S) any       { return s }
func SliceToAny(s []S) any        { return s }
func MapToAny(s map[int]In) any   { return s }
func Assigned(s S) any            { var x any; x = s; return x }
func Declared(s S) any            { var x any = s; return x }
func Elem(s S) []any              { return []any{1, s} }
func Appended(l []any, s S) []any { return append(l, s) }
func Argument(s S) int            { return takes(s) }
func Converted(s S) any           { return any(s) }
func Two(s S) (any, error)        { return two(s) }
func Panics(s S)                  { panic(s) }
func Assert(x any) int            { s, _ := x.(S); return s.N }
func TypeSwitch(x any) int {
	switch x.(type) {
	case *S:
		return 1
	}
	return 0
}
func Print(s S) string { return fmt.Sprint(s) }

func takes(x any) int    { return 0 }
func two(s S) (S, error) { return s, errors.New("e") }

func CaseOfAny(x any, s S) bool {
	switch x {
	case s:
		return true
	}
	return false
}

func RangeToAny(xs []S) (v any) {
	for _, v = range xs {
	}
	return v
}

func RangeMapToAny(xs map[string]*S) (v any) {
	for _, v = range xs {
	}
	return v
}

// Code that the model has only as a function of its arguments.

func Value(f func(S) int, s S) int { return f(s) }
func Result(f func() S) int        { return f().N }
func Sort(l []S)                   { sort.Slice(l, func(i, j int) bool { return l[i].N < l[j].N }) }

type Sizer interface{ Size(s S) int }

func Method(z Sizer, s S) int { return z.Size(s) }

// A type argument: in the generic code the type is only T.

func Twice(f func(S) bool, s S) bool { return twice(f, s, S{N: s.N}) }

func Box(s S) int { return G[S]{s}.N() }

func twice[T any](f func(T) bool, x, y T) bool { return f(x) == f(y) }

type G[T any] struct{ V T }

func (g G[T]) N() int { return 1 }

// An interface of the package, with an implementation that has such a struct in it.

type Shape interface{ Area() int }

type Holds struct{ V S }

func (h Holds) Area() int { return h.V.N }

func ShapeValue(f func(Shape) bool, a Shape) bool { return f(a) }

func ShapeEqual(a, b Shape) bool { return a == b }

func ShapeAny(a Shape) any { return a }

// A conversion to another struct type: the two can leave out different fields.

type Other struct {
	N int
	w io.Writer
}

func Convert(s S) Other { return Other(s) }

// State.

var last S

func SetLast(n int) { last = S{N: n} }

func Last() int { return last.N }

var start S

func init() { start.N = 1 }

func Start() int { return start.N }

// A struct that keeps being left out.

type Embeds struct {
	io.Writer
	N int
}

type Blank struct {
	_ io.Writer
	N int
}

type Err struct {
	N int
	w io.Writer
}

func (e *Err) Error() string { return "e" }

type Waits struct {
	N int
	c chan int
}

type Gives struct {
	N int
	f func(chan int)
}

func Use(a Embeds, b Blank, c *Err, d Waits, e Gives) int { return a.N + b.N + c.N + d.N + e.N }

// Two structs that contain each other: the model leaves out the fields of the cycle.
type Ring struct {
	root *Link
	N    int
}

type Link struct {
	in *Ring
	N  int
}

func Root(r *Ring) int { return r.root.N }

func InRing(l Link) bool { return l.in == nil }

func SetRoot(r *Ring) { r.root = nil }

func Same(a, b Link) bool { return a == b }

// The cycle goes through a map key.
type ViaKey struct{ p *Keyer }

type Keyer struct{ m map[ViaKey]int }

func KeyPtr(v ViaKey) bool { return v.p == nil }

func KeyLen(k Keyer) int { return len(k.m) }

// A node is refused as a whole. The address of a marked struct names it, if it has no tag of its own.
//
//lean:heap
type marked[X any] struct {
	next *marked[int]
	v    X
}

func Marked(x int) int { return x }

// A type argument in the type of a field: in h.b.Twice, T is S, and no code there names it.
type Crate[T any] struct{ v T }

func (b Crate[T]) Twice(f func(T) bool, x T) bool { return f(b.v) == f(x) }

type Holder struct {
	b  Crate[S]
	p  *Crate[S]
	m  map[string]Crate[S]
	l  List[S]
	ph Phantom[S]
	o  Outer[S]
	N  int
}

type List[T any] []T

func (l List[T]) Twice(f func(T) bool) bool { return f(l[0]) == f(l[1]) }

type Phantom[T any] struct{ n int }

func (p Phantom[T]) Twice(f func(T) bool, a, b T) bool { return f(a) == f(b) }

type Outer[T any] struct{ in Crate[T] }

func (o Outer[T]) Twice(f func(T) bool, x T) bool { return o.in.Twice(f, x) }

func HField(f func(S) bool, h Holder, s S) bool   { return h.b.Twice(f, s) }
func HPtr(f func(S) bool, h Holder, s S) bool     { return h.p.Twice(f, s) }
func HMap(f func(S) bool, h Holder, s S) bool     { return h.m["a"].Twice(f, s) }
func HList(f func(S) bool, h Holder) bool         { return h.l.Twice(f) }
func HPhantom(f func(S) bool, h Holder, s S) bool { return h.ph.Twice(f, s, s) }
func HOuter(f func(S) bool, h Holder, s S) bool   { return h.o.Twice(f, s) }
func HValue(h Holder) func(func(S) bool, S) bool  { return h.b.Twice }
func HRange(f func(S) bool, h Holder, s S) bool {
	for _, b := range h.m {
		if b.Twice(f, s) {
			return true
		}
	}
	return false
}

func Delete(m map[any]int, s S) { delete(m, s) }
