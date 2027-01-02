// Package trustedstatefulreject has //lean:trusted functions that can give the translated code
// a function with a state. A function value of the model has none, so f() == f() has a proof
// for each of them, and is false in Go (issue #1077).
package trustedstatefulreject

import (
	"bytes"
	"errors"
	"reflect"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
)

type counter struct{ n int }

func (c *counter) inc() int { c.n++; return c.n }

func (c *counter) all() *int { return &c.n }

type incer interface{ inc() int }

type box struct {
	f func() int
	n int
}

type failure struct{ f func() int }

func (*failure) Error() string { return "" }

func add(p *int) { *p++ }

//lean:trusted
func Variable() func() int { n := 0; return func() int { n++; return n } }

//lean:trusted
func Param(p int) func() int { return func() int { p += 2; return p } }

//lean:trusted
func Method() func() int { return (&counter{}).inc }

//lean:trusted
func MethodLater() func() int { c := &counter{}; f := c.inc; return f }

//lean:trusted
func Call() func() int { c := &counter{}; return func() int { return c.inc() } }

//lean:trusted
func CallValue() func() int { c := counter{}; return func() int { return c.inc() } }

//lean:trusted
func Interface() func() int { var i incer = &counter{}; return i.inc }

//lean:trusted
func Elem() func() int { s := []int{0}; return func() int { s[0]++; return s[0] } }

//lean:trusted
func Key() func() int { m := map[int]int{}; return func() int { m[0]++; return m[0] } }

//lean:trusted
func Array() func() int { a := [2]int{}; return func() int { a[0]++; return a[0] } }

//lean:trusted
func Address() func() int { n := 0; return func() int { add(&n); return n } }

//lean:trusted
func Pointer() func() int { n := 0; p := &n; return func() int { add(p); return n } }

//lean:trusted
func Loop() func() int {
	n := 0
	return func() int {
		m := n
		for n = range 3 {
		}
		return m
	}
}

//lean:trusted
func Deferred() func() int { n := 0; return func() int { defer func() { n++ }(); return n } }

//lean:trusted
func Library() func() int { s := []int{1, 2}; return func() int { slices.Reverse(s); return s[0] } }

//lean:trusted
func Builder() func() int {
	var b strings.Builder
	return func() int { b.WriteString("a"); return b.Len() }
}

//lean:trusted
func Buffer() func() int {
	b := new(bytes.Buffer)
	return func() int { b.WriteString("a"); return b.Len() }
}

//lean:trusted
func Atomic() func() int { var n atomic.Int64; return func() int { return int(n.Add(1)) } }

//lean:trusted
func AtomicMethod() func(int64) int64 { var n atomic.Int64; return n.Add }

//lean:trusted
func Channel() func() int { c := make(chan int, 3); return func() int { c <- 1; return len(c) } }

//lean:trusted
func Receive() func() int {
	c := make(chan int, 2)
	c <- 1
	c <- 2
	return func() int { return <-c }
}

// Whole gives its slice to the caller, which can write it.
//
//lean:trusted
func Whole() func() []int { s := []int{1}; return func() []int { return s } }

//lean:trusted
func Reflect() func() int {
	n := 0
	v := reflect.ValueOf(&n)
	return func() int { v.Elem().SetInt(1); return n }
}

// Away gives the memory away: the caller can write it.
//
//lean:trusted
func Away() func() *int { c := &counter{}; return func() *int { return c.all() } }

//lean:trusted
func Once() func() int { n := 0; return sync.OnceValue(func() int { n++; return n }) }

//lean:trusted
func Nested() func() func() int {
	return func() func() int { n := 0; return func() int { n++; return n } }
}

//lean:trusted
func Result() (f func() int) { n := 0; f = func() int { n++; return n }; return }

//lean:trusted
func Struct() box { return box{(&counter{}).inc, 1} }

//lean:trusted
func Slice() []func() int { return []func() int{(&counter{}).inc} }

//lean:trusted
func Assert() func() int { var x any = (&counter{}).inc; return x.(func() int) }

//lean:trusted
func Switch() func() int {
	var x any = (&counter{}).inc
	switch f := x.(type) {
	case func() int:
		return f
	}
	return nil
}

//lean:trusted
func Made() error { return &failure{(&counter{}).inc} }

// Unpack gets the function of Made.
//
//lean:trusted
func Unpack(err error) func() int { return err.(*failure).f }

// As gets it too.
//
//lean:trusted
func As(err error) func() int {
	var x *failure
	errors.As(err, &x)
	return x.f
}

//lean:trusted
func Generic[T any]() T { var x any = (&counter{}).inc; return x.(T) }

//lean:trusted
func Argument(g func(func() int) int) int { n := 0; return g(func() int { n++; return n }) }

// Pair has the variable in two functions: one writes it, and the other reads it.
//
//lean:trusted
func Pair() (func(), func() int) { n := 0; return func() { n++ }, func() int { return n } }

// Alias reads it through a pointer.
//
//lean:trusted
func Alias() (func(), func() int) { n := 0; p := &n; return func() { n++ }, func() int { return *p } }

// Stop panics after some calls.
//
//lean:trusted
func Stop(g func(func(int))) (n int) {
	g(func(x int) {
		if n > 3 {
			panic("stop")
		}
		n += x
	})
	return n
}

// Limit gives a result that depends on the variable.
//
//lean:trusted
func Limit(g func(func(int) bool)) (n int) { g(func(x int) bool { n += x; return n < 3 }); return n }

// Shift divides, which can panic.
//
//lean:trusted
func Shift(g func(func(int))) (n int) { n = 5; g(func(x int) { n /= x; n = 10 / n }); return n }

type kept struct {
	f func(int)
	s []int
}

// Append writes the array of the slice that it gives.
//
//lean:trusted
func Append() kept {
	all := make([]int, 0, 8)
	return kept{func(x int) { all = append(all, x) }, all[:1]}
}

//lean:trusted
func AppendTwo() (func(int), []int) {
	all := make([]int, 0, 8)
	return func(x int) { all = append(all, x) }, all[:1]
}

// AppendWhole gives the slice itself, and an append of the caller has the same array.
//
//lean:trusted
func AppendWhole() (func(int), []int) {
	all := make([]int, 0, 8)
	return func(x int) { all = append(all, x) }, all
}

// AppendPart gives g the function and a part of the array.
//
//lean:trusted
func AppendPart(g func(func(int), []int) bool) bool {
	all := make([]int, 0, 8)
	return g(func(x int) { all = append(all, x) }, all[:1])
}

// AppendOther has another name for the array.
//
//lean:trusted
func AppendOther(g func(func(int), []int) bool) bool {
	s := make([]int, 8)
	all := s[:0]
	return g(func(x int) { all = append(all, x) }, s)
}

// AppendLater gets it later.
//
//lean:trusted
func AppendLater(g func(func(int), []int) bool) bool {
	var all []int
	s := make([]int, 8)
	all = s[:0]
	return g(func(x int) { all = append(all, x) }, s)
}

// AppendAddress has the address of an element.
//
//lean:trusted
func AppendAddress(g func(func(int), *int) bool) bool {
	all := []int{1}
	p := &all[0]
	return g(func(x int) { all = append(all, x) }, p)
}

// AppendOnce gives the literal to the library, which gives a function that calls it.
//
//lean:trusted
func AppendOnce() (func(), []int) {
	var all []int
	return sync.OnceFunc(func() { all = append(all, 1) }), all
}

type holder struct{ f func(int) }

func (h *holder) set(f func(int)) { h.f = f }

// AppendStore gives it to a method that keeps it.
//
//lean:trusted
func AppendStore() (holder, []int) {
	all := make([]int, 0, 8)
	h := &holder{}
	h.set(func(x int) { all = append(all, x) })
	return *h, all
}

// AppendLocal gives it to a function of the body that keeps it.
//
//lean:trusted
func AppendLocal(g func(func(int))) (func(int), []int) {
	var r func(int)
	g = func(f func(int)) { r = f }
	all := make([]int, 0, 8)
	g(func(x int) { all = append(all, x) })
	return r, all
}

// AppendSet has a function that is no parameter.
//
//lean:trusted
func AppendSet() (r func(int), all []int) {
	set := func(f func(int)) { r = f }
	set(func(x int) { all = append(all, x) })
	return
}

// AppendMethod gives it to a method of its parameter that keeps it.
//
//lean:trusted
func AppendMethod(h *holder) []int {
	all := make([]int, 0, 8)
	h.set(func(x int) { all = append(all, x) })
	return all
}

// AppendBack can get the literal back from g.
//
//lean:trusted
func AppendBack(g func(func(int)) func(int)) (func(int), []int) {
	all := make([]int, 0, 8)
	return g(func(x int) { all = append(all, x) }), all
}

// AppendArg gives g the function and the slice.
//
//lean:trusted
func AppendArg(g func(func(int), []int) bool) bool {
	all := make([]int, 0, 8)
	return g(func(x int) { all = append(all, x) }, all)
}

// AppendParam has the array of its parameter.
//
//lean:trusted
func AppendParam(g func(func(int), []int) bool, s []int) bool {
	all := slices.Grow(s, 1)
	return g(func(x int) { all = append(all, x) }, s)
}

// AppendFrom starts with an append to its parameter.
//
//lean:trusted
func AppendFrom(g func(func(int), []int) bool, s []int) bool {
	var all []int
	all = append(s, 1)
	return g(func(x int) { all = append(all, x) }, s)
}

// Whole2 writes an array that has another name.
//
//lean:trusted
func Whole2(g func(func(int), []int) bool) bool {
	var a [2]int
	s := a[:]
	return g(func(x int) { a = [2]int{x, x} }, s)
}

// Panic has a loop that a panic stops.
//
//lean:trusted
func Panic(g func(func(int) bool)) (n int) {
	for x := range g {
		if n > 3 {
			panic("stop")
		}
		n += x
	}
	return n
}

// Break gives the iterator a function that must not run after it gives false.
//
//lean:trusted
func Break(g func(func(int) bool)) (n int) {
	for x := range g {
		n += x
		if n > 3 {
			break
		}
	}
	return n
}

//lean:trusted
func Return(g func(func(int) bool)) int {
	for x := range g {
		return x
	}
	return 0
}

//lean:trusted
func Label(g func(func(int) bool)) (n int) {
outer:
	for range 2 {
		for x := range g {
			n += x
			continue outer
		}
	}
	return n
}

func helper() func() int { return Variable() }

//lean:trusted
func Through() func() int { return helper() }

//lean:trusted
func NoBody() func() int
