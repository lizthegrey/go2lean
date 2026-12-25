package anyifacekey

import "strconv"

// The name of an interface in the model has its methods without the names of
// the parameters, and tells a variadic parameter from a slice.

func A(x any) bool {
	_, ok := x.(interface {
		Get(a int, b strconv.NumError) (c int)
	})
	return ok
}

func B(x any) bool {
	_, ok := x.(interface {
		Get(int, strconv.NumError) int
	})
	return ok
}

func Variadic(x any) bool {
	_, ok := x.(interface{ Get(a ...int) })
	return ok
}

func Slice(x any) bool {
	_, ok := x.(interface{ Get(a []int) })
	return ok
}

// The error types of the package that the model has are known not to
// implement the interfaces. An error of type Code cannot be made in the
// model, so it is not in the list.
type Err struct{ N int }

func (e *Err) Error() string { return "err" }

type Code int

func (c Code) Error() string { return "code" }
