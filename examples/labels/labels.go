// Package labels has goto, and break and continue with a label (go2lean
// issue #998). A label that the code jumps back to has an invariant and a
// measure of its own, as a loop does.
package labels

// CountIn returns the number of elements of a that are in b.
//
//lean:ensures 0 <= result && result <= len(a)
func CountIn(a, b []int) int {
	n := 0
	//lean:invariant 0 <= n && n <= i && i <= len(a)
	//lean:decreases len(a) - i
outer:
	for i := 0; i < len(a); i++ {
		//lean:invariant 0 <= n && n <= i && i < len(a)
		for _, y := range b {
			if y == a[i] {
				n++
				continue outer
			}
		}
	}
	return n
}

// Find returns the first index of x in a, or -1.
//
//lean:ensures -1 <= result && result < len(a)
//lean:ensures result >= 0 ==> a[result] == x
//lean:ensures result == -1 ==> forall k int :: 0 <= k && k < len(a) ==> a[k] != x
func Find(a []int, x int) int {
	pos := 0
	//lean:invariant pos == 0 && forall k int :: 0 <= k && k < i ==> a[k] != x
	for i, v := range a {
		if v == x {
			pos = i
			goto found
		}
	}
	return -1

	//lean:invariant 0 <= pos && pos < len(a) && a[pos] == x
found:
	return pos
}

// Digits returns the number of decimal digits of n.
//
//lean:requires n >= 0
//lean:ensures result >= 1
//lean:ensures n < 10 ==> result == 1
func Digits(n int) int {
	d := 1
	//lean:invariant n >= 0 && 1 <= d && d <= 1 + entry(n) - n
	//lean:invariant entry(n) < 10 ==> n == entry(n)
	//lean:decreases n
again:
	if n >= 10 {
		n /= 10
		d++
		goto again
	}
	return d
}

// Words returns the number of runs of elements of a that are not 0. The code
// is a state machine with two labels: each has an invariant and a measure, and
// the invariant of word must also hold where the code comes to it from above.
//
//lean:ensures 0 <= result && result <= len(a)
func Words(a []int) int {
	i, n := 0, 0
	//lean:invariant 0 <= n && n <= i && i <= len(a)
	//lean:decreases len(a) - i
space:
	if i == len(a) {
		return n
	}
	i++
	if a[i-1] == 0 {
		goto space
	}
	n++
	//lean:invariant 0 <= n && n <= i && i <= len(a)
	//lean:decreases len(a) - i
word:
	if i == len(a) {
		return n
	}
	i++
	if a[i-1] != 0 {
		goto word
	}
	goto space
}
