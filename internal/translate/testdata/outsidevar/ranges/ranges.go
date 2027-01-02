// Package ranges ranges over a method of the error of a caller.
package ranges

var err error

func Keep(e error) { err = e }

func Touch() {
	for range err.(interface{ All(func(int) bool) }).All {
	}
}

// Later does it in a function literal.
func Later() {
	f := func() {
		for range err.(interface{ All(func(int) bool) }).All {
		}
	}
	f()
}
