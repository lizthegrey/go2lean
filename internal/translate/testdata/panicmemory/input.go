// Package panicmemory reads a package-level variable, and panics with values that have no
// memory of it (issue #1363).
package panicmemory

import (
	"encoding/hex"
	"errors"
	"fmt"
	"slices"
	"strconv"
)

var t = []byte("00")

var names = []string{"1"}

var errShort = errors.New("short")

// Element panics with a number.
//
//lean:may_panic
//lean:ensures true
func Element() { panic(t[0]) }

// Text panics with a text about t.
//
//lean:may_panic
//lean:ensures true
func Text() { panic(fmt.Sprint("length ", len(t))) }

// Copy panics with new memory.
//
//lean:may_panic
//lean:ensures true
func Copy() { panic(slices.Clone(t)) }

// Sentinel panics with an error that holds no memory.
//
//lean:may_panic
//lean:ensures true
func Sentinel() { panic(errShort) }

// Parse panics with an error of the library, which has no memory of its arguments.
//
//lean:may_panic
//lean:ensures true
func Parse() {
	if _, err := strconv.Atoi(names[0]); err != nil {
		panic(err)
	}
}

// Decode panics with an error of the library, which gets t itself.
//
//lean:may_panic
//lean:ensures true
func Decode(dst []byte) {
	if _, err := hex.Decode(dst, t); err != nil {
		panic(err)
	}
}

// Function panics with a function that has only new memory.
//
//lean:may_panic
//lean:ensures true
func Function() { c := slices.Clone(t); panic(func() []byte { return c }) }

// Walk panics with the error of a function that gets a literal which reads t.
//
//lean:may_panic
//lean:ensures true
func Walk() {
	if err := each(func(int) error { _ = t[0]; return nil }); err != nil {
		panic(err)
	}
}

func each(f func(int) error) error {
	if f == nil {
		return nil
	}
	return f(1)
}

// Own panics with the memory of its caller.
//
//lean:may_panic
//lean:ensures true
func Own(b []byte) { panic(b) }

// First is right in Go: nothing writes t.
//
//lean:ensures r == 48
func First() (r byte) { return t[0] }
