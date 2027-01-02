// Package loopendedreject has the places where a contract cannot have ended().
package loopendedreject

// Ensures is no invariant.
//
//lean:ensures ended()
func Ensures(n int) int { return n }

// Again is a loop from a label.
//
//lean:ensures true
func Again(n int) int {
	i := 0
	//lean:invariant 0 <= i && (ended() ==> i == 77)
	//lean:decreases n - i
again:
	if i < n {
		i++
		goto again
	}
	return i
}
