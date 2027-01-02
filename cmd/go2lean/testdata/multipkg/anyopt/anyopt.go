// Package anyopt has an any in a struct and in a named type.
package anyopt

type Kind int

type Opt struct {
	Name string
	Val  any
}

type Vals []any

func (o Opt) Int() int {
	if n, ok := o.Val.(int); ok {
		return n
	}
	return -1
}

func Mk(n int) Opt { return Opt{"k", Kind(n)} }

func Len(vs Vals) int { return len(vs) }

type Box[T any] struct{ V T }

func Get[T any](b Box[T]) T { return b.V }

type Pair struct {
	A, B Opt
	M    map[string]any
}
