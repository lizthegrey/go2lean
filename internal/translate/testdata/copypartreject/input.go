// Package copypartreject copies a part of a slice whose elements hold memory, and then writes the
// memory through one of its two names (issue #1566).
package copypartreject

type T struct{ xs []int }

type L struct {
	t []T
	a []any
	n int
}

//lean:may_panic
func Dst(l *L) int { r := make([]T, 2); copy(r, l.t[1:]); r[0].xs[0] = 5; return l.t[1].xs[0] }

//lean:may_panic
func Src(l *L) int { r := make([]T, 2); copy(r, l.t[:1]); l.t[0].xs[0] = 5; return r[0].xs[0] }

//lean:may_panic
func Param(a []T) int { r := make([]T, 2); copy(r, a[1:2]); r[0].xs[0] = 5; return a[1].xs[0] }

//lean:may_panic
func Overlap(l *L) { copy(l.t[1:], l.t[:1]) }

//lean:may_panic
func Ptr(a []*T) int { r := make([]*T, 2); copy(r, a[:1]); r[0].xs = nil; return len(a[0].xs) }

//lean:may_panic
func Lit(l *L) int {
	f := func(a []T) int { r := make([]T, 2); copy(r, a[1:]); r[0].xs[0] = 5; return a[1].xs[0] }
	return f(l.t)
}

//lean:may_panic
func Captured(l *L) int {
	r := make([]T, 2)
	f := func() { copy(r, l.t[1:]) }
	f()
	r[0].xs[0] = 5
	return l.t[1].xs[0]
}

//lean:may_panic
func (l *L) tail() []T { r := make([]T, 2); copy(r, l.t[1:]); return r }

//lean:may_panic
func Caller(l *L) int { r := l.tail(); r[0].xs[0] = 9; return l.t[1].xs[0] }

//lean:may_panic
func put(d, s []T) { copy(d, s[1:]) }

//lean:may_panic
func CallerPut(d, s []T) int { put(d, s); d[0].xs[0] = 4; return s[1].xs[0] }

//lean:may_panic
func part[E any](a []E) []E { r := make([]E, 2); copy(r, a[1:2]); return r }

//lean:may_panic
func CallerGeneric(a []T) int { r := part(a); r[0].xs[0] = 3; return a[1].xs[0] }

//lean:may_panic
func Count(d, s []T) int { n := 1 + copy(d, s[1:]); d[0].xs[0] = 4; return s[1].xs[0] + n }

//lean:may_panic
func rows(a, b [][]int) { copy(a[1:], b[:1]) }

type H struct{ x, y [][]int }

//lean:may_panic
func Fields(h *H) { rows(h.x, h.y) }

//lean:may_panic
func Parts(a [][]int) { rows(a[1:], a[:1]) }
