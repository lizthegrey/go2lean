// Package lib asserts an any to interfaces that an error of package app
// implements (issue #1071).
package lib

type Coder interface{ Code() int }

// LibErr does not implement Coder.
type LibErr struct{ N int }

func (e LibErr) Error() string { return "lib" }

func IsCoder(err error) bool {
	var x any = err
	_, ok := x.(Coder)
	return ok
}
