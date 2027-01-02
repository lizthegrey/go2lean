// Package copypart copies a part of a slice whose elements can hold memory, and compares with Go
// (TestNilStructDefer).
package copypart

type T struct{ xs []int8 }

//lean:may_panic
func Any(a, b int8, s string, k, l uint8) (any, any, int) {
	i := int(k % 4)
	j := i + int(l)%(4-i)
	src := []any{a, s, b}
	r := make([]any, 2)
	n := copy(r, src[i:j])
	return r[0], r[1], n
}

//lean:may_panic
func Structs(x, y int8, k uint8) (int, int, int8) {
	i := int(k % 5) // 2 and more panic
	src := []T{{[]int8{x}}, {[]int8{x, y}}, {nil}}
	r := make([]T, 2)
	n := copy(r[1:], src[i:])
	return n, len(r[0].xs), r[1].xs[0]
}

func tail[E any](a []E, i int) []E { r := make([]E, len(a)); copy(r, a[i:]); return r }

//lean:may_panic
func Generic(x, y int8, k uint8) (int8, int) {
	i := int(k % 4) // 2 and more panic
	r := tail([]T{{[]int8{x}}, {[]int8{y, x}}}, i)
	return r[0].xs[0], len(r[0].xs)*10 + len(r[1].xs)
}
