// Package errinsideok is errinside with a pure String, which is no error. The
// String of depinside.D is pure too, which only the package depinside knows. The Error prints an
// interface, which can hold an address, so the trusted function cannot give it (issue #1956).
package errinsideok

import "example.com/fmtcross/depinside"

type A struct{}

func (A) Foo() int       { return 1 }
func (A) String() string { return "a" }

//lean:trusted
func New() error { return depinside.E{V: A{}} }

//lean:requires e != nil
//lean:ensures true
func Text(e error) string { return e.Error() }
