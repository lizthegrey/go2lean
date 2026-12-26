// A part of a slice for a ... parameter has the rules of a slice argument.
package p

import "fmt"

type box struct{ s []int }

func put(b *box, n int, xs ...int) { b.s = xs }

func Keep(b *box, a []int) {
	a[0] = 1
	put(b, 1, a[:2]...)
}

func id(xs ...int) []int { return xs }

func Res(a []int) int {
	r := id(a[:2]...)
	a[0] = 1
	return r[0]
}

func both(dst []int, xs ...int) { dst[0] = xs[0]; dst[1] = xs[0] }

func Over(a []int) { both(a, a[:2]...) }

var g []int

func global(xs ...int) { g = xs }

func Glob(a []int) {
	a[0] = 1
	global(a[:2]...)
}

func deep(xs ...[]int) { xs[0][0] = 1 }

func Deep(a [][]int, b []int) {
	b[0] = 1
	deep(a[:1]...)
}

func Lit(a []int) int {
	a[0] = 1
	f := func(xs ...int) int { return xs[0] }
	return f(a[:1]...)
}

func Std(a []any) string {
	a[0] = 1
	return fmt.Sprint(a[:1]...)
}
