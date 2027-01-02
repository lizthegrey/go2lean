// Package errassertproof asserts an error to an interface that error types of the
// package implement (issue #1630). The contract of each function Bad… is false, or
// go2lean does not know that it is true.
package errassertproof

import "errors"

// causer and adder are interfaces with an error type for each of T and *T.
type causer interface{ Cause() error }

type adder interface{ Add(n, m int) int }

// ptr implements causer and adder as *ptr only.
type ptr struct {
	cause error
	n     int
}

//lean:requires p != nil
func (p *ptr) Error() string { return "ptr" }

//lean:requires p != nil
//lean:ensures (result == nil) == (p.cause == nil)
func (p *ptr) Cause() error { return p.cause }

//lean:requires p != nil
//lean:ensures result == p.n
func (p *ptr) Add(n, m int) int { return p.n }

// val implements adder as val and as *val.
type val struct{ n int }

func (v val) Error() string { return "val" }

//lean:ensures result == m
func (v val) Add(n, m int) int { return m }

// text implements adder as text; go2lean has no model of a *text as an error.
type text string

func (t text) Error() string { return string(t) }

//lean:ensures result == n
func (t text) Add(n, m int) int { return n }

// other implements neither.
type other struct{ n int }

func (o other) Error() string { return "other" }

//lean:ensures result == 5
func PtrAdd() int {
	var err error = &ptr{nil, 5}
	if a, ok := err.(adder); ok {
		return a.Add(1, 2)
	}
	return 0
}

//lean:ensures result == 2
func ValAdd() int {
	var err error = val{5}
	if a, ok := err.(adder); ok {
		return a.Add(1, 2)
	}
	return 0
}

//lean:ensures result == 2
func ValPtrAdd() int {
	var err error = &val{5}
	if a, ok := err.(adder); ok {
		return a.Add(1, 2)
	}
	return 0
}

//lean:ensures result == 1
func TextAdd() int {
	var err error = text("x")
	if a, ok := err.(adder); ok {
		return a.Add(1, 2)
	}
	return 0
}

//lean:ensures !result
func ValCauser() bool {
	var err error = val{5}
	_, ok := err.(causer)
	return ok
}

//lean:ensures !result
func OtherAdder() bool {
	var err error = other{5}
	a, ok := err.(adder)
	return ok || a != nil
}

//lean:ensures !result
func NewAdder() bool {
	_, ok := errors.New("x").(adder)
	return ok
}

//lean:ensures !result
func NilAdder() bool {
	var err error
	_, ok := err.(adder)
	return ok
}

// Wrapped gives back the cause of the error that it makes.
//
//lean:requires e != nil
//lean:ensures result
func Wrapped(e error) bool {
	type causer interface{ Cause() error }
	var err error = &ptr{e, 1}
	c, ok := err.(causer)
	if !ok {
		return false
	}
	return c.Cause() != nil
}

// May returns a value that depends on the error, or panics.
//
//lean:may_panic
//lean:requires n > 0
//lean:ensures result == n
func May(n int) int {
	var err error = &ptr{nil, n}
	a, _ := err.(adder)
	return a.Add(1, 2)
}

// BadResult has the wrong result.
//
//lean:ensures result == 7
func BadResult() int {
	var err error = &ptr{nil, 5}
	if a, ok := err.(adder); ok {
		return a.Add(1, 2)
	}
	return 0
}

// BadUnknown calls the method of an error that it does not know.
//
//lean:ensures true
func BadUnknown(err error) int {
	if a, ok := err.(adder); ok {
		return a.Add(1, 2)
	}
	return 0
}

// BadUnknownPanic permits a panic, and the method may do more than that.
//
//lean:may_panic
//lean:ensures true
func BadUnknownPanic(err error) int {
	if a, ok := err.(adder); ok {
		return a.Add(1, 2)
	}
	return 0
}

// BadUnknownOk says that no other type is an adder.
//
//lean:ensures !result
func BadUnknownOk(err error) bool {
	switch err.(type) {
	case *ptr, val, *val:
		return false
	}
	_, ok := err.(adder)
	return ok
}

// BadNil calls a method of nil.
//
//lean:ensures true
func BadNil() int {
	var err error = other{5}
	a, _ := err.(adder)
	return a.Add(1, 2)
}
