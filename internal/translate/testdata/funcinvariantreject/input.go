// Package funcinvariantreject has //lean:invariant lines in the comment of a
// function that no loop, or not each loop, can have.
package funcinvariantreject

//lean:invariant 0 <= n
func NoLoop(n int) int { return n }

var tab [4]int

// An init function has no contract.
//
//lean:invariant 0 <= i
func init() {
	for i := range tab {
		tab[i] = i
	}
}

func Tab() int { return tab[1] }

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

// Label has a loop that a goto makes, and no for loop. The label has its own
// lines.
//
//lean:invariant 0 <= i
func Label(n int) int {
	i := 0
	//lean:decreases n - i
again:
	if i < n {
		i++
		goto again
	}
	return i
}
