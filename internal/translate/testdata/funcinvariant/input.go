// Package funcinvariant has //lean:invariant lines in the comment of a
// function: each is an invariant of each loop of the function.
package funcinvariant

// Fill has the line for two loops, and an invariant of its own on the second.
//
//lean:requires n <= len(b)
//lean:ensures len(b) == len(old(b))
//lean:invariant len(b) == len(old(b))
func Fill(b []byte, n int) {
	switch {
	case n > 100:
		for i := range n {
			b[i] = 1
		}
	default:
		//lean:invariant 0 <= i
		//lean:decreases n - i
		for i := 0; i < n; i++ {
			b[i] = 2
		}
	}
}

// Nested has the line for a loop in a loop, and for one with a label.
//
//lean:ensures 0 <= result
//lean:invariant 0 <= s && s <= 1
func Nested(n int) int {
	s := 0
outer:
	for i := range n {
		for j := range n {
			if i == j {
				s = 1
				continue outer
			}
		}
	}
	return s
}
