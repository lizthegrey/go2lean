// Package closurepanic has function values that panic with values that have no memory of
// the code around them (issue #1374).
package closurepanic

import (
	"errors"
	"slices"
	"strconv"
)

//lean:trusted
//lean:ensures true
func run(f func()) {
	defer func() { _ = recover() }()
	f()
}

// Text panics with a string and with an element.
//
//lean:ensures r == 0
func Text() (r byte) {
	b := []byte{0}
	run(func() {
		if len(b) == 0 {
			panic("empty")
		}
		panic(b[0])
	})
	return b[0]
}

// Copy panics with new memory.
//
//lean:ensures r == 0
func Copy() (r byte) {
	b := []byte{0}
	run(func() { panic(slices.Clone(b)) })
	return b[0]
}

// Error panics with a captured error, and with one of the library.
//
//lean:requires len(s) > 0
//lean:ensures r == 0
func Error(s []string) (r int) {
	err := errors.New("x")
	run(func() {
		if _, e := strconv.Atoi(s[0]); e != nil {
			panic(e)
		}
		panic(err)
	})
	return 0
}

type box struct{ b []byte }

//lean:may_panic
func (x box) check() {
	if len(x.b) == 0 {
		panic("empty")
	}
}

// Method uses a method value that panics with a string.
//
//lean:ensures r == 0
func Method() (r byte) {
	x := box{[]byte{0}}
	run(x.check)
	return x.b[0]
}

//lean:trusted
func runErr(f func(error)) {
	defer func() { recover() }()
	f(nil)
}

//lean:may_panic
func check(err error) {
	if err != nil {
		panic(err)
	}
}

// Named uses a named function that panics with an error.
//
//lean:ensures r == 0
func Named() (r byte) {
	b := []byte{0}
	runErr(check)
	return b[0]
}
