// Package deferrecv defers methods whose receiver Go needs at the defer statement: one of an
// interface, and one of a value behind a pointer (issue #1840).
package deferrecv

import "os"

type T interface {
	M()
	N(n int)
}

type A struct{ n int }

func (a A) M() {}

func (a A) N(n int) {}

// Code ends the program with the value of the receiver.
func (a A) Code() { os.Exit(a.n) }

func (a *A) P() {}

type B struct{ a *A }

func none() T { return nil }

func exit8() int { os.Exit(8); return 1 }

// Exit ends the program, and not at the call of M: Go panics at the defer statement.
func Exit() {
	var t T
	defer t.M()
	os.Exit(7)
}

// Value has a method to call.
func Value() {
	var t T = A{1}
	defer t.M()
	os.Exit(7)
}

// Args runs the arguments before Go looks for the method.
func Args() {
	var t T
	defer t.N(exit8())
	os.Exit(7)
}

func Result() {
	defer none().M()
	os.Exit(7)
}

func Loop() {
	ts := []T{A{1}, nil}
	for _, t := range ts {
		defer t.M()
	}
	os.Exit(7)
}

func Nested(n int) {
	var t T
	if n > 0 {
		defer t.M()
	}
	os.Exit(7)
}

// Pointer copies the value behind the pointer at the defer statement.
func Pointer() {
	var a *A
	defer a.M()
	os.Exit(7)
}

func PointerArgs() {
	var b B
	defer b.a.N(exit8())
	os.Exit(7)
}

func PointerValue() {
	a := &A{3}
	defer a.Code()
}

// PointerMethod gets the nil pointer, and does not read it.
func PointerMethod() {
	var a *A
	defer a.P()
	os.Exit(7)
}
