// Package writernilreject compares an io.Writer with nil in places that cannot
// read an input, and compares other types of the system with nil.
package writernilreject

import (
	"io"
	"log"
	"os"
)

var out io.Writer = os.Stdout

// The value of a package-level variable.
var none = out == nil

//lean:ensures true
func Var() bool { return none }

// A function literal.
//
//lean:ensures true
func Lit(w io.Writer) bool {
	f := func(v io.Writer) bool { return v == nil }
	return f(w)
}

//lean:ensures result == (w == nil)
func Contract(w io.Writer) bool { return w == nil }

// The model has one writer: w == v would be true for each two writers.
//
//lean:ensures result ==> w == v
func Two(w, v io.Writer) bool { return true }

//lean:ensures result ==> f != nil
func FileContract(f *os.File) bool { return true }

// Go compares the elements of an array and the fields of a struct one by one.
//
//lean:requires len(a) == 1 && len(b) == 1
//lean:ensures a == b
func Array(a, b [1]io.Writer) {}

//lean:ensures a != b
func Files(a, b [1]*os.File) {}

type Out struct {
	N int
	W io.Writer
}

//lean:ensures a == b
func Struct(a, b Out) {}

type Log struct{ L *log.Logger }

//lean:ensures a == b
func Nested(a, b [2]struct {
	N int
	L Log
}) {
}

//lean:ensures true
func InCode(a, b Out) bool { return a == b }

type Plain struct {
	N  int
	XS [2]string
}

// This comparison is not an error.
//
//lean:ensures a == b ==> a.N == b.N
func Accepted(a, b Plain) {}

//lean:requires w != nil
func Param(w io.Writer) int { return 1 }

//lean:ensures true
func Switch(w io.Writer) bool {
	switch w {
	case nil:
		return true
	}
	return false
}

//lean:ensures true
func Other(w, v io.Writer) bool { return w == v }

//lean:ensures true
func Reader(r io.Reader) bool { return r == nil }

//lean:ensures true
func File(f *os.File) bool { return f == nil }

//lean:ensures true
func Logger(l *log.Logger) bool { return l == nil }

//lean:ensures true
func Pass() bool { return Is(nil) }

//lean:ensures true
func Is(w io.Writer) bool { return w == nil }
