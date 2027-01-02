// Package defertypeargreject defers calls of generic functions with type
// arguments for which the model does other things than Go (issue #1575).
package defertypeargreject

import "slices"

type P struct{ X int }

func Same[T comparable](a, b T) {
	if a != b {
		panic("different")
	}
}

func Zero[T comparable](want T) {
	z := make([]T, 1)
	if z[0] == want {
		panic("zero")
	}
}

// In Go the addresses are different, so this panics.
func Pointers() { defer Same(&P{1}, &P{1}) }

func Explicit(p, q *P) { defer Same[*P](p, q) }

// In Go the zero value is [2]int{0, 0}, so this panics.
func Arrays() { defer Zero([2]int{0, 0}) }

// NaN != NaN, so this panics if f is a NaN.
func Floats(f float64) { defer Same(f, f) }

func Branch(c bool) {
	if c {
		defer Same(&P{1}, &P{1})
	}
}

func Loop(xs []int) {
	for range xs {
		defer Same(&P{1}, &P{1})
	}
}

func Library(ps []*P, p *P) { defer slices.Contains(ps, p) }
