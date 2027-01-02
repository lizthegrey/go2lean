// Package anyq has an any that holds a struct with a field of a package that
// this one does not import. fmt prints "?", the text of its trusted String: run-diff
// compares the types and the fields in place of that.
package anyq

import "example.com/multipkg/inner"

// W holds the struct.
type W struct{ D inner.W }

// String gives the text that go2lean once printed for such a value.
//
//lean:trusted
func (w W) String() string { return "?" }

// F gives a W.
func F(n int) any { return W{D: inner.MkW(n)} }

// Is takes any: the test gives it no W.
func Is(x any) bool {
	_, ok := x.(int)
	return ok
}
