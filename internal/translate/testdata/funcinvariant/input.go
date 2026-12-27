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

// Nested has the line for a loop in a loop.
//
//lean:ensures 0 <= result
//lean:invariant 0 <= s && s <= 1
func Nested(n int) int {
	s := 0
	for i := range n {
		for j := range n {
			if i == j {
				s = 1
				break
			}
		}
	}
	return s
}

// Label has the line for its loop, and not for the label, where i has no
// meaning: the code only jumps forward to it.
//
//lean:ensures 0 <= result && result <= len(a)
//lean:invariant 0 <= s && s <= i
func Label(a []int, x int) int {
	s := 0
	for i, v := range a {
		if v == x {
			goto found
		}
		s = i
	}
	return len(a)
	//lean:invariant 0 <= s && s <= len(a)
found:
	return s
}

// Again has the line for the loop that its label makes.
//
//lean:requires 0 <= n
//lean:ensures result == n
//lean:invariant 0 <= i && i <= n
func Again(n int) int {
	i := 0
	//lean:decreases n - i
again:
	if i < n {
		i++
		goto again
	}
	return i
}

// Has has a loop, and no function around it.
var Has = func(a []int, x int) bool {
	for _, v := range a {
		if v == x {
			return true
		}
	}
	return false
}
