// Package errtreereject calls errors.Is, errors.As and errors.Unwrap in a program
// with an error type whose Is, As and Unwrap methods have an effect that the model
// does not have (issue #872).
package errtreereject

import "errors"

var ErrX = errors.New("x")

var N int

type E struct{ c int }

func (E) Error() string { return "e" }

func (E) Is(target error) bool { N++; return false }

type A struct{ c int }

func (A) Error() string { return "a" }

func (A) As(target any) bool { N++; return false }

type U[T any] struct{ x T }

func (U[T]) Error() string { return "u" }

func (U[T]) Unwrap() error { N++; return nil }

type Known struct{ n int }

func (k Known) Error() string { return "known" }

//lean:ensures result == 0
func Is(err error) int {
	N = 0
	_ = errors.Is(err, ErrX)
	return N
}

//lean:ensures result == 0
func As(err error) int {
	N = 0
	var k Known
	_ = errors.As(err, &k)
	return N
}

//lean:ensures result == 0
func Unwrap(err error) int {
	N = 0
	_ = errors.Unwrap(err)
	return N
}

// Nil: errors.Is with nil calls no method.
//
//lean:ensures true
func Nil(err error) bool { return errors.Is(err, nil) }
