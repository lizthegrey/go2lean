// Package outsidegeneric has generic functions that give a value of a caller back, so the state is
// unknown after a call of its method (issue #1161). The functions with a name that starts with Ok
// give them a value of the program.
package outsidegeneric

import "errors"

var count int

func Reset() { count = 0 }

func id[T any](x T) T { return x }

func twice[T any](x T) T { return id(x) }

func first[T any](xs []T) T { return xs[0] }

func get[K comparable, V any](m map[K]V, k K) V { return m[k] }

type box[T any] struct{ v T }

func mk[T any](x T) box[T] { return box[T]{x} }

func (b box[T]) get() T { return b.v }

func show(e error) string { return id(e).Error() }

func Id(e error) string { count = 1; return id(e).Error() }

func Twice(e error) string { count = 1; return twice(e).Error() }

func First(e error) string { count = 1; return first([]error{e}).Error() }

func Get(m map[string]error) string { count = 1; return get(m, "a").Error() }

func Make(e error) string { count = 1; b := mk(e); return b.v.Error() }

func Method(e error) string { count = 1; b := box[error]{e}; return b.get().Error() }

func Show(e error) string { count = 1; return show(e) }

func OkInt(n int) int { count = 1; return id(n) }

func OkNew() string { count = 1; return id(errors.New("a")).Error() }
