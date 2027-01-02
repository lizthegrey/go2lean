// Package loopendedreject has the places where a contract cannot have ended().
package loopendedreject

// Ensures is no invariant.
//
//lean:ensures ended()
func Ensures(n int) int { return n }

// Outer goes on with the outer loop, which has not ended.
//
//lean:ensures true
func Outer(a, b []int) int {
	n := 0
	//lean:invariant 0 <= n && (ended() ==> n == 0)
outer:
	for i := range a {
		for _, y := range b {
			if y == a[i] {
				continue outer
			}
		}
	}
	return n
}

// Inner leaves the inner loop for the end of the outer one.
//
//lean:ensures true
func Inner(a, b []int) int {
	n := 0
outer:
	for i := range a {
		//lean:invariant 0 <= n && (ended() ==> n == 0)
		for _, y := range b {
			if y == a[i] {
				break outer
			}
		}
	}
	return n
}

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

// Out leaves the loop for a label.
//
//lean:ensures true
func Out(n int) int {
	i := 0
	//lean:invariant 0 <= i && (ended() ==> i == 77)
	//lean:decreases n - i
	for i < n {
		i++
		if i == 3 {
			goto out
		}
	}
	i = 1
out:
	return i
}
