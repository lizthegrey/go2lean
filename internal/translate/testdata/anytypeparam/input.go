package anytypeparam

// The answer depends on the type argument, which the model does not have.

type CE struct{ N int }

func (e CE) Error() string { return "ce" }
func (e CE) Get() int      { return e.N }

func has[T any](x any) bool {
	_, ok := x.(interface{ Get() T })
	return ok
}

func Bad() bool { return has[int](CE{3}) }

func param[T any](x any) bool {
	_, ok := x.(interface{ Set([]T) })
	return ok
}

func itself[T any](x any) bool {
	_, ok := x.(T)
	return ok
}

func cases[T any](x any) int {
	switch x.(type) {
	case interface{ Get() T }:
		return 1
	case T, nil:
		return 2
	}
	return 0
}

type Getter[T any] interface{ Get() T }

func named[T any](x any) bool {
	_, ok := x.(Getter[T])
	return ok
}

func Use() (bool, bool, bool, int, bool) {
	return has[int](1), param[int](1), itself[int]("a"), cases[int](1), named[int](1)
}
