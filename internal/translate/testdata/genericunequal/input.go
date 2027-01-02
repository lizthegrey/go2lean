// Package genericunequal has functions that are left out of the model, as they use a
// channel, and that give a generic function with a contract a type whose == is not an
// equality (issue #1778): each contract is false for the call.
package genericunequal

import "cmp"

func wait() {
	c := make(chan int, 1)
	c <- 1
	<-c
}

//lean:ensures r
func Float[T comparable](a T) (r bool) { return a == a }

func CallFloat(x float64) bool { wait(); return Float(x) }

//lean:ensures r
func Ordered[T cmp.Ordered](a T) (r bool) { return a <= a }

func CallOrdered(x float32) bool { wait(); return Ordered(x) }

// == of two any values with a slice panics.
//
//lean:ensures r
func Any[T comparable](a T) (r bool) { return a == a }

func CallAny(x any) bool { wait(); return Any(x) }

type in struct{ err error }

//lean:ensures r
func Field[T comparable](a T) (r bool) { return a == a }

func CallField(x in) bool { wait(); return Field(x) }

//lean:ensures r
func Array[T comparable](a T) (r bool) { return a == a }

func CallArray(x [2]complex128) bool { wait(); return Array(x) }

//lean:ensures r
func Value[T comparable](a T) (r bool) { return a == a }

func CallValue(x float64) bool {
	wait()
	f := Value[float64]
	return f(x)
}

// The float goes through another generic function, which is left out too.
//
//lean:ensures r
func Far[T comparable](a T) (r bool) { return a == a }

func through[P comparable](x P) bool { wait(); return Far([1]P{x}) }

func further[P comparable](x P) bool { wait(); return through(x) }

func CallFar(x float64) bool { return further(x) }

// A generic type, whose instance has no name in the code that uses it.
type Set[K comparable] struct{ m map[K]int }

//lean:ensures result >= 0
func (s Set[K]) Len() int { return len(s.m) }

func newSet[K comparable]() *Set[K] { wait(); return &Set[K]{m: map[K]int{}} }

func CallSet(x float64) int {
	s := newSet[float64]()
	s.m[x] = 1
	return s.Len()
}

// The float goes through a method, whose type parameter is not the one of its type.
//
//lean:ensures r
func InMethod[T comparable](a T) (r bool) { return a == a }

type box[K comparable] struct{ x K }

func (b *box[Q]) check() bool { wait(); return InMethod(b.in()) }

func (b box[K]) in() K { return b.x }

func CallMethod(x float64) bool { return (&box[float64]{x}).check() }

//lean:ensures r
func InField[T comparable](a T) (r bool) { return a == a }

type chanBox[K comparable] struct {
	x K
	c chan K
}

func (b chanBox[K]) check() bool { return InField([1]K{b.x}) }

func CallField2(x any) bool { return chanBox[any]{x: x}.check() }
