// Package unseenmemory has functions that run function values that go2lean does not see, or
// give them the memory of a package-level variable, but not both (issue #1351).
package unseenmemory

import (
	"errors"
	"slices"
)

var (
	arr [2]byte
	sl  = []byte{0, 1}
	// ErrX has no memory that a caller can write.
	ErrX = errors.New("x")
)

// Clone gives f new memory.
//
//lean:ensures true
func Clone(f func([]byte)) {
	if f != nil {
		f(slices.Clone(sl))
	}
}

// Element gives f a number.
//
//lean:ensures true
func Element(f func(byte) byte) (r byte) {
	if f != nil {
		r = f(arr[0])
	}
	return r
}

// Index gives f each element.
//
//lean:ensures true
func Index(f func(byte) bool) int {
	if f == nil {
		return 0
	}
	return slices.IndexFunc(sl, f)
}

func size(b []byte) int { return len(b) }

// Size gives f the result of a function that reads the variable.
//
//lean:ensures true
func Size(f func(int)) {
	if f != nil {
		f(size(arr[:]))
	}
}

func both(f func([]byte), b, u []byte) (r byte) {
	if f != nil {
		f(b)
	}
	if len(u) > 0 {
		r = u[0]
	}
	return r
}

// Other gives f the memory of its caller, and only reads the variable.
//
//lean:ensures true
func Other(f func([]byte), b []byte) byte { return both(f, b, arr[:]) }

// Sentinel gives f an error.
//
//lean:ensures true
func Sentinel(f func(error)) {
	if f != nil {
		f(ErrX)
	}
}

func each(f func([]byte)) {
	if f != nil {
		f(arr[:])
	}
}

// Known gives each a literal that go2lean translates, and no other function calls each.
//
//lean:ensures true
func Known() { each(func(s []byte) { _ = len(s) }) }

func apply(b []byte, f func([]byte)) {
	if f != nil {
		f(b)
	}
}

// Unrelated gives the variable to a literal, and the memory of its caller to f.
//
//lean:ensures true
func Unrelated(f func([]byte), x []byte) {
	apply(arr[:], func(s []byte) { _ = len(s) })
	if f != nil {
		g := func(s []byte) { f(s) }
		g(x)
	}
}

func wrap(f func([]byte)) func([]byte) { return func(s []byte) { f(s) } }

// Wrapped gives f the memory of its caller, through a literal of wrap.
//
//lean:ensures true
func Wrapped(f func([]byte), x []byte) {
	if f != nil {
		g := wrap(f)
		g(x)
	}
}

//lean:trusted
func set() { Clone(func(s []byte) { s[0] = 7 }) }

// F is right in Go: set writes no variable.
//
//lean:ensures r == 0
func F() (r byte) { set(); return arr[0] + sl[0] }
