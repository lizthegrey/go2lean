// Package defertypearg defers calls of generic functions and methods, with type
// arguments that the model has.
package defertypearg

type Key struct {
	A int
	B string
}

func Same[T comparable](a, b T) {
	if a != b {
		panic("different")
	}
}

func Through[T comparable](a T) { defer Same(a, a) }

type Box[T comparable] struct{ v T }

func (x Box[T]) Check(b T) {
	if x.v != b {
		panic("different")
	}
}

func Ints(a, b int) { defer Same(a, b) }

func Structs(a int, b string) { defer Same[Key](Key{a, b}, Key{A: a}) }

func Method(a, b int) { defer Box[int]{a}.Check(b) }

func Nested(a, b int) {
	if a > 0 {
		defer Same(a, b)
	}
}
