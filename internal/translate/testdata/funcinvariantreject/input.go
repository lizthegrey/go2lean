// Package funcinvariantreject has //lean:invariant lines in the comment of a
// function that no loop, or not each loop, can have.
package funcinvariantreject

//lean:invariant 0 <= n
func NoLoop(n int) int { return n }

// Scope names a variable that the first loop does not have.
//
//lean:invariant 0 <= j
func Scope(n int) int {
	s := 0
	for range n {
		s = 1
	}
	//lean:decreases n - j
	for j := 0; j < n; j++ {
		s = 2
	}
	return s
}
