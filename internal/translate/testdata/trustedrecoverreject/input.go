// Package trustedrecoverreject has //lean:trusted functions that write the memory of a value
// that they recover, keep it, or give it back. The code that panics can have it too (issue
// #1419).
package trustedrecoverreject

import (
	"errors"
	"fmt"
	"reflect"
)

type failure struct{ n byte }

func (f *failure) Error() string { return "failure" }

//lean:trusted
func Field(f func()) { defer func() { recover().(*failure).n = 7 }(); f() }

// F is false in Go, which gives 7.
//
//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	var err error = &failure{}
	Field(func() { panic(err) })
	var t *failure
	if errors.As(err, &t) {
		return t.n
	}
	return 1
}

//lean:trusted
func Variable(f func()) {
	defer func() {
		r := recover()
		if e, ok := r.(*failure); ok {
			e.n = 7
		}
		panic(r)
	}()
	f()
}

//lean:trusted
func Wrapped(f func()) {
	defer func() {
		if e, ok := recover().(*failure); ok {
			e.n = 7
			panic(fmt.Errorf("x: %w", e))
		}
	}()
	f()
}

//lean:trusted
func Alias(f func()) {
	defer func() {
		r := recover()
		s := r
		s.(*failure).n = 7
	}()
	f()
}

//lean:trusted
func Elem(f func()) { defer func() { recover().([]byte)[0] = 7 }(); f() }

//lean:trusted
func Switch(f func()) {
	defer func() {
		switch e := recover().(type) {
		case *failure:
			e.n++
		}
	}()
	f()
}

//lean:trusted
func As(f func()) {
	defer func() {
		var e *failure
		if err, ok := recover().(error); ok && errors.As(err, &e) {
			e.n = 7
		}
	}()
	f()
}

//lean:trusted
func Library(f func()) {
	defer func() { reflect.ValueOf(recover()).Elem().Field(0).SetUint(7) }()
	f()
}

func fix(r any) { r.(*failure).n = 7 }

//lean:trusted
func Helper(f func()) { defer func() { fix(recover()) }(); f() }

func done() {
	if e, ok := recover().(*failure); ok {
		e.n = 7
	}
}

//lean:trusted
func Named(f func()) { defer done(); f() }

func run(f func()) { defer done(); f() }

//lean:trusted
func Deep(f func()) { run(f) }

//lean:trusted
func Result(f func()) (e *failure) {
	defer func() { e, _ = recover().(*failure) }()
	f()
	return nil
}

// Own writes only memory that it has. It is an error too: the rule does not look for the panic.
//
//lean:trusted
func Own(s []int) { defer func() { recover().([]int)[0] = 2 }(); panic(s) }

type fail struct{ get func() []byte }

func (fail) Error() string { return "fail" }

var table = []byte{0}

// Panic gives away a function that gives the memory of table.
//
//lean:may_panic
func Panic() { panic(errors.Join(fail{func() []byte { return table }})) }

//lean:may_panic
func Wrap() { panic(fmt.Errorf("x: %w", fail{func() []byte { return table }})) }

var last any

//lean:trusted
func Keep(f func()) { defer func() { last = recover() }(); f() }

//lean:trusted
func Append(f func()) {
	defer func() { _ = append(recover().([]byte)[:0], 7) }()
	f()
}

//lean:trusted
func Give(f func(), g func(any)) { defer func() { g(recover()) }(); f() }

//lean:trusted
func Later(f func()) {
	defer func() {
		r := recover()
		go func() { r.(*failure).n = 7 }()
	}()
	f()
}

//lean:trusted
func Send(f func(), c chan any) { defer func() { c <- recover() }(); f() }

//lean:trusted
func Dynamic(f func()) {
	defer func() { recover().(interface{ Set(int) }).Set(7) }()
	f()
}

//lean:trusted
func Closure(f func()) (g func()) {
	defer func() { r := recover(); g = func() { r.(*failure).n = 7 } }()
	f()
	return nil
}

//lean:trusted
func Call(f func()) {
	defer func() { recover().(fail).get()[0] = 7 }()
	f()
}

func odd(f func(), n int) {
	if n > 0 {
		even(f, n-1)
	}
}

func even(f func(), n int) {
	odd(f, n-1)
	turn(f, n)
}

func turn(f func(), n int) {
	defer done()
	odd(f, n)
}

//lean:trusted
func Loop(f func()) { odd(f, 3) }
