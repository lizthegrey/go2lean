// Package anydep takes and gives an any.
package anydep

import "fmt"

type Kind int

type P struct {
	X int
	K Kind
}

type hid struct{ A int }

type E struct{ N int }

func (e E) Error() string { return "e" }

func IsNil(x any) bool { return x == nil }

func IsInt(x any) bool { _, ok := x.(int); return ok }

func IsKind(x any) bool { _, ok := x.(Kind); return ok }

func IsStringer(x any) bool { _, ok := x.(fmt.Stringer); return ok }

func IsErr(x any) bool { _, ok := x.(error); return ok }

func Which(x any) int {
	switch x.(type) {
	case nil:
		return 0
	case int:
		return 1
	case P:
		return 2
	case fmt.Stringer:
		return 3
	case error:
		return 4
	}
	return 5
}

func Give(n int) any {
	switch n {
	case 0:
		return nil
	case 1:
		return Kind(1)
	case 2:
		return P{n, 2}
	case 3:
		return hid{n}
	case 4:
		return E{n}
	}
	return n
}

func Count(xs ...any) int { return len(xs) }
