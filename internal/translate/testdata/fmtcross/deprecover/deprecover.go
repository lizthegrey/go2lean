// Package deprecover writes the memory of a value that it recovers (issue #1419).
package deprecover

import "errors"

// Failure has a number.
type Failure struct{ N int }

func (f *Failure) Error() string { return "failure" }

// Run changes the value of a panic of f.
func Run(f func()) {
	defer func() {
		var e *Failure
		if err, ok := recover().(error); ok && errors.As(err, &e) {
			e.N = 7
		}
	}()
	f()
}

// Read only reads it.
func Read(f func()) (s string) {
	defer func() {
		if err, ok := recover().(error); ok {
			s = err.Error()
		}
	}()
	f()
	return ""
}
