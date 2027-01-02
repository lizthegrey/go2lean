// Package treelengthreject has length(p) of a struct with no field that points to it.
package treelengthreject

type flat struct{ k int }

//lean:ensures length(f) == 0
func Flat(f *flat) int { return f.k }

// kids points to itself only through a slice, which length does not follow.
type kids struct {
	kids []kids
	k    int
}

//lean:ensures length(x) == 0
func Kids(x *kids) int { return x.k }

type other[T any] struct {
	next *other[int]
	v    T
}

// Other: next points to another type, for a T that is not int.
//
//lean:ensures length(x) == 0
func Other[T any](x *other[T]) T { return x.v }
