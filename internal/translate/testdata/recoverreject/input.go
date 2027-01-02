// Package recoverreject has uses of recover that the model does not have.
package recoverreject

import (
	"fmt"
	"os"
	"sync"
)

func ok(e *error) {
	if r := recover(); r != nil {
		*e = fmt.Errorf("x")
	}
}

// value uses the value of the panic.
func value(e *error) {
	if r := recover(); r != nil {
		*e = fmt.Errorf("%v", r)
	}
}

// late does not get to recover if e is nil: then the panic goes on.
func late(e *error) {
	if e == nil {
		return
	}
	recover()
}

func twice() {
	recover()
	recover()
}

func maybe(x int) {
	if x > 0 && recover() != nil {
		return
	}
}

type T struct{ n int }

func (t *T) method() { recover() }

func generic[X any](x X) { recover() }

//lean:trusted
func trusted() { recover() }

func again(n int) {
	recover()
	if n > 0 {
		again(n - 1)
	}
}

func quiet() { recover() }

func note() {}

// Trusted gives 0 after a panic, and the model does not see the recover.
//
//lean:may_panic
//lean:ensures result == 5
func Trusted(xs []int) int {
	defer trusted()
	if len(xs) == 0 {
		panic("empty")
	}
	return 5
}

//lean:ensures true
func Late(xs []int) int {
	x := xs[0]
	defer quiet()
	return x
}

//lean:ensures true
func Nested(xs []int) int {
	if len(xs) > 1 {
		defer quiet()
	}
	return xs[0]
}

//lean:ensures true
func Loop(xs []int) int {
	for range xs {
		defer quiet()
	}
	return xs[0]
}

//lean:ensures true
func Two(xs []int) int {
	defer quiet()
	defer note()
	return xs[0]
}

//lean:ensures true
func Literal(xs []int) (n int) {
	defer func() { recover() }()
	return xs[0]
}

//lean:ensures true
func InLiteral(xs []int) int {
	f := func() int {
		defer quiet()
		return xs[0]
	}
	return f()
}

//lean:ensures true
func Value() {
	f := quiet
	f()
}

func fact(n int) int {
	if n <= 0 {
		return 1
	}
	return n * fact(n-1)
}

//lean:ensures true
func Recursion(n int) int {
	defer quiet()
	return fact(n)
}

var mu sync.Mutex

//lean:ensures true
func Lock(x int) int {
	defer quiet()
	mu.Lock()
	x = 10 / x
	mu.Unlock()
	return x
}

func locked(x int) int {
	mu.Lock()
	x = 10 / x
	mu.Unlock()
	return x
}

//lean:ensures true
func LockIn(x int) int {
	defer quiet()
	return locked(x)
}

var count int

//lean:ensures true
func State(xs []int) int {
	defer quiet()
	count++
	return xs[0]
}

// Shared gives a part of its parameter after a panic.
//
//lean:ensures true
func Shared(dst []int, i int) (out []int) {
	defer quiet()
	out = dst
	dst[i] = 1
	return nil
}

func take(e *error, xs []int) { recover() }

//lean:ensures true
func Arg(xs []int) (err error) {
	defer take(&err, xs)
	return nil
}

//lean:ensures true
func Local(xs []int) int {
	defer ok(new(error))
	return xs[0]
}

// Both has two kinds of panic.
//
//lean:may_panic
//lean:on_panic true
func Both() {}

// Result names a result, which a function that panics does not have.
//
//lean:on_panic result == 0
func Result(xs []int) int { return xs[0] }

// Written reads what the function wrote.
//
//lean:on_panic xs[0] == 1
func Written(xs []int, i int) {
	xs[0] = 1
	xs[i] = 2
}

// Panicking is not in a function that calls recover.
//
//lean:ensures panicking()
func Panicking() {}

//lean:ensures true
func Calls(e *error, t *T) {
	value(e)
	late(e)
	twice()
	maybe(1)
	t.method()
	generic(1)
	again(2)
}

//lean:may_panic
func stop() { os.Exit(3) }

// Stops panics, and its deferred call ends the program.
//
//lean:on_panic true
//lean:ensures false
func Stops(xs []int) {
	defer stop()
	panic("x")
}

func stops(xs []int) {
	defer stop()
	panic("x")
}

func reaches(xs []int) { stops(xs) }

// Exits recovers, but Go ends the program before that.
//
//lean:ensures result == 0
func Exits(xs []int) int {
	defer quiet()
	reaches(xs)
	return 1
}

// at panics before it loops, and the model can stop in the loop.
//
//lean:may_block
//lean:may_panic
func at(xs []int, i int) int {
	for xs[i] != 0 {
		i -= 2
	}
	return i
}

// SetsNil sets a parameter that it writes to nil: a deferred call can see it.
//
//lean:ensures true
func SetsNil(p *int) (err error) {
	defer ok(&err)
	*p = 1
	p = nil
	return nil
}

// Blocks recovers, and the model would say nothing about its result.
//
//lean:may_block
//lean:ensures err == nil
func Blocks(xs []int) (n int, err error) {
	defer ok(&err)
	return at(xs, 0), nil
}

//lean:may_block
//lean:on_panic len(xs) == 0
func Waits(xs []int) int {
	for xs[0] != 0 {
		xs = xs[2:]
	}
	return 0
}

func put(e *int, a int) {
	if recover() != nil {
		*e = a
	}
}

// ArgResult reads its result at the defer, where it is zero.
//
//lean:ensures true
func ArgResult(xs []int) (n int) {
	defer put(&n, n+1)
	return xs[0]
}

// Once ends the program after the panic.
//
//lean:on_panic true
//lean:ensures false
func Once() {
	var o sync.Once
	defer o.Do(stop)
	panic("x")
}

// Rows would have rows of a length that the model does not know.
//
//lean:ensures true
func Rows(xs []int, i int) (r [2][3]int) {
	defer quiet()
	r[0][1] = xs[i]
	return
}
