// Package genericresult has contracts about the result of a generic function that go2lean
// translates once for each type.
package genericresult

// Same has a result of the type parameter: it is signed in one definition only.
//
//lean:ensures result == t
func Same[T uint8 | int8](t T) T { return t }

// Two has two results.
//
//lean:ensures result0 == len(s) && result1 == n
func Two[T string | []byte](s T, n int) (int, int) { return len(s), n }

// Sum uses both definitions of Two.
//
//lean:requires len(s) < 1000 && len(b) < 1000
//lean:ensures result == len(s) + len(b)
func Sum(s string, b []byte) int {
	n, _ := Two(s, 1)
	m, _ := Two(b, 2)
	return n + m
}
