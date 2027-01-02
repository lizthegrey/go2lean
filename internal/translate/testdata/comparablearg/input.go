// Package comparablearg has type arguments that == compares in the model as
// in Go (issue #1122).
package comparablearg

type S struct{ N int }

func Eq[T comparable](a, b T) bool { return a == b }

func Through[T comparable](a, b T) bool { return Eq(a, b) }

type Pair[T any, K comparable] struct {
	v T
	k K
}

func (p Pair[T, K]) Has(k K) bool { return p.k == k }

func First[T any](a, b T) T { return a }

func Values() bool { return Eq(1, 2) && Through("a", "b") && Eq(S{1}, S{2}) }

// Any: nothing compares a value of a type parameter with the constraint any.
func Any(p *S) bool { return Pair[*S, int]{p, 1}.Has(1) && First(p, p) != nil }
