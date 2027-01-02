// Package dep has functions that take or give an any.
package dep

func Is(x any) bool { _, ok := x.(int); return ok }

func Give(n int) any { return n }

// Two gives an any and a number.
func Two(n int) (any, int) { return n, n }

func Count(xs ...any) int { return len(xs) }

func Size(m map[string]any) int { return len(m) }

func Call(f func(any) bool) int { return 1 }

type S struct{ N int }

func (s S) Is(x any) bool { return Is(x) }

// The type argument can be an any: the values are of the caller.
func Id[T any](x T) T { return x }

type Pair[K comparable, V any] struct {
	Key K
	Val V
}

func First[K comparable, V any](p Pair[K, V]) K { return p.Key }

func (p Pair[K, V]) Value() V { return p.Val }

func (p Pair[K, V]) With(v V) Pair[K, V] { return Pair[K, V]{p.Key, v} }
