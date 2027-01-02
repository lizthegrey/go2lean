// Package deferunion defers calls of generic functions that have a definition for each
// type (issue #1577).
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

func skip[T string | []byte](n int) {
	if n > 3 {
		panic("big")
	}
}

//lean:requires len(s) <= 3
//lean:ensures result == len(s)
func Text(s string) int {
	defer short(s)
	return len(s)
}

func Two(s string, b []byte) int {
	defer short(b)
	defer pair(4, s, b, b)
	return len(s)
}

// The code gives the type arguments: no argument has them.
func Explicit(n int) int {
	defer skip[string](n)
	defer skip[[]byte](n + 1)
	return n
}

func inner[T string | []byte](x T) int {
	defer short(x)
	return len(x)
}

func Inner(s string, b []byte) int { return inner(s) + inner(b) }

func Nested(c bool, s string) int {
	if c {
		defer short(s)
	}
	return len(s)
}

func Loop(xs []string) int {
	for _, x := range xs {
		defer short(x)
	}
	return len(xs)
}
