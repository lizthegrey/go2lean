// Package typebox has generic structs, and structs that another package cannot write.
package typebox

import "example.com/multipkg/typebox/internal/sec"

type Box[T any] struct{ V T }

func Mk[T any](v T) Box[T] { return Box[T]{v} }

type Pair[A comparable, B any] struct {
	A A
	B B
}

type Hidden struct{ a, B int }

func MkHidden(n int) Hidden { return Hidden{n, n + 1} }

type Inner struct{ K sec.K }

func MkInner(n int) Inner { return Inner{sec.K{A: n}} }

// Tag has no value of type T.
type Tag[T any] struct{ N int }
