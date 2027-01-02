// Package leandowords has functions whose names Lean reads as something else:
// assert and erased start an element of a do block (issue #1529), and run-diff
// and refute write goShow, showResult, toString and IO in the namespace of the
// package (issue #868).
package leandowords

//lean:ensures result == n
func assert(n int) int { return n }

//lean:ensures result == n
func erased(n int) int { return n }

//lean:ensures result == n
func goShow(n int) int { return n }

//lean:ensures result == n
func showResult(n int) int { return n }

//lean:ensures result == n
func toString(n int) int { return n }

type IO struct{ N int }

type GoShow struct{ N int }

//lean:ensures result
func F(n int) bool { return assert(n) == n && erased(n) == n }

//lean:ensures result.N == n
func G(n int) IO {
	assert(n)
	return IO{goShow(showResult(toString(n)))}
}

//lean:ensures result.N == x.N
func H(x IO) GoShow { return GoShow{x.N} }
