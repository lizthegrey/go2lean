// Package errstackproof has an error type with a field that points to a slice,
// as the stack of github.com/pkg/errors (issue #1630). The proof of each
// function Bad… fails, and no other.
package errstackproof

import (
	"errors"
	"runtime"
)

type stack []uintptr

// Len reads the slice behind the pointer.
//
//lean:requires s != nil
//lean:ensures result == len(*s)
func (s *stack) Len() int { return len(*s) }

type withStack struct {
	msg string
	*stack
}

//lean:requires w != nil
func (w *withStack) Error() string { return w.msg }

func callers() *stack {
	const depth = 4
	var pcs [depth]uintptr
	n := runtime.Callers(3, pcs[:])
	var st stack = pcs[0:n]
	return &st
}

//lean:ensures result != nil
func sized(n int) *stack {
	if n < 0 || n > 100 {
		n = 0
	}
	st := make(stack, n)
	return &st
}

// Callers makes an error with the stack of its caller.
//
//lean:ensures result != nil
func Callers(msg string) error { return &withStack{msg, callers()} }

// Words gives back the length that it puts in the error.
//
//lean:ensures 0 <= result
func Words(n int) int {
	var err error = &withStack{"x", sized(n)}
	var w *withStack
	if errors.As(err, &w) {
		if w.stack != nil {
			return w.stack.Len()
		}
	}
	return 0
}

// NoStack finds the nil pointer in the error.
//
//lean:ensures result
func NoStack() bool {
	var err error = &withStack{"x", nil}
	var w *withStack
	if errors.As(err, &w) {
		return w.stack == nil
	}
	return false
}

// Part has a slice of an array that it filled.
//
//lean:requires 0 <= n && n <= 4
//lean:ensures result == n
func Part(n int) int {
	var a [4]int
	a[0] = 7
	st := a[:n]
	return len(st)
}

// PartValue reads the array through the slice.
//
//lean:ensures result == 7
func PartValue() int {
	var a [4]int
	a[1] = 7
	st := a[1:3]
	return st[0]
}

// BadStack claims that the error has no stack.
//
//lean:ensures result
func BadStack() bool {
	var err error = &withStack{"x", sized(1)}
	var w *withStack
	if errors.As(err, &w) {
		return w.stack == nil
	}
	return false
}

// BadPart can panic.
//
//lean:ensures true
func BadPart(n int) int {
	var a [4]int
	st := a[:n]
	return len(st)
}

// BadRoom needs the capacity past the length, which the model does not have.
//
//lean:ensures true
func BadRoom() int {
	var a [4]int
	st := a[:1]
	st = st[:3]
	return len(st)
}
