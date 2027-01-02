// Package depifacearg has generic code that converts a value to its type parameter, for
// ifacearg (issue #1768).
package depifacearg

func To[T any](x any) T { return to[T](x) }

func to[T any](x any) T { return x.(T) }

func Same[T any](x T) T { return x }

type Box[T any] struct{ X any }

func (b Box[E]) Get() E { return b.X.(E) }
