// Package orderednamereject has constraints with other types than cmp.Ordered (issue #1566).
package orderednamereject

import "cmp"

// fewer has no string.
type fewer interface {
	~int | ~int8 | ~int16 | ~int32 | ~int64 |
		~uint | ~uint8 | ~uint16 | ~uint32 | ~uint64 | ~uintptr |
		~float32 | ~float64
}

// more has the complex types too, which have no <.
type more interface {
	cmp.Ordered | ~complex64 | ~complex128
}

// exact has one type with no ~.
type exact interface {
	~int | ~int8 | ~int16 | ~int32 | ~int64 |
		~uint | ~uint8 | ~uint16 | ~uint32 | ~uint64 | ~uintptr |
		~float32 | ~float64 | string
}

// both is an intersection.
type both interface {
	cmp.Ordered
	~int | ~string
}

type method interface {
	cmp.Ordered
	String() string
}

func Fewer[T fewer](a, b T) bool   { return a < b }
func More[T more](a, b T) bool     { return a == b }
func Exact[T exact](a, b T) bool   { return a < b }
func Both[T both](a, b T) bool     { return a < b }
func Method[T method](a, b T) bool { return a < b }
