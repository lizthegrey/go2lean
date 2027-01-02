// Package deferunion defers calls of generic functions that have a definition for each type.
package deferunion

func short[T string | []byte](x T) {
	if len(x) > 3 {
		panic("long")
	}
}

func pair[T, U string | []byte](n int, x T, ys ...U) {
	if len(x)+len(ys) > n {
		panic("long")
	}
}

//lean:ensures len(s) <= 3 && result == len(s)
func Text(s string) int { defer short(s); return len(s) }

//lean:requires len(b) <= 3
//lean:ensures result == len(b)
func Bytes(b []byte) int { defer short(b); return len(b) }

func Const() int { defer short("ab"); return 1 }

func Pair(s string, b []byte) int { defer pair(4, s, b, b); return len(s) }

func Empty(s string) int { defer pair[string, []byte](4, s); return len(s) }

func inner[T string | []byte](x T) int { defer short(x); defer pair(5, x, "a"); return len(x) }

func Inner(s string, b []byte) int { return inner(s) + inner(b) }

func Order(s string) (n int) { defer short(s); s = s + "abc"; return len(s) }

func Nested(c bool, s string) int {
	if c {
		defer short(s)
	}
	return len(s)
}

func Twice(s string, b []byte) int { defer short(s); defer short(b); return len(b) }

func Loop(xs []string) int {
	for _, x := range xs {
		defer short(x)
	}
	return len(xs)
}

// The test cannot call skip: no parameter has the type T (issue #1714).
func skip[T string | []byte](n int) {
	if n > 3 {
		panic("big")
	}
}

func Explicit(n int) int { defer skip[string](n); defer skip[[]byte](n + 1); return n }

func zero[T any](n int) int { return n }

func Zero(n int) int { return zero[string](n) }
