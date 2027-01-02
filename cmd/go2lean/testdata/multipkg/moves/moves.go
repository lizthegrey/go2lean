// Package moves has functions that can neither print a value that they get nor keep it.
package moves

type List struct{ Xs []any }

func (l *List) Add(x any) { l.Xs = append(l.Xs, x) }

func (l *List) Size() int { return len(l.Xs) }

func Size(x any) int { return 1 }

func Id(x any) any { return x }

type Box[T any] struct{ V T }

func Mk[T any](v T) Box[T] { return Box[T]{v} }
