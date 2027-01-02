// Package ifaceconvert has values that become an interface value in an argument
// of a generic function, and in an assignment of two results (issue #1906).
package ifaceconvert

import (
	"cmp"
	"net/http"
)

type Shape interface{ Area() int }

type Square struct{ N int }

func (s Square) Area() int { return s.N * s.N }

func id[T any](x T) T { return x }

func first[T any](x T, n int) T { return x }

func all[T any](xs ...T) int { return len(xs) }

func two() (Square, bool) { return Square{N: 2}, true }

// Generic gives a Square as a Shape.
func Generic(s Square) Shape { return id[Shape](s) }

// GenericTwo has a second argument.
func GenericTwo(s Square) Shape { return first[Shape](s, 1) }

// GenericAll has a variadic parameter.
func GenericAll(s Square) int { return all[Shape](s, nil, s) }

// Assign gives the results of two by variables.
func Assign() (Shape, bool) {
	var s Shape
	var ok bool
	s, ok = two()
	return s, ok
}

// Same returns the results as they are.
func Same() (Square, bool) { return two() }

// Handler gives a handler to generic code.
func Handler(h http.Handler) http.Handler { return id(h) }

// Or gives the first pointer that is not nil.
func Or(p, q *int) *int { return cmp.Or(p, q) }
