// Package loopended has invariants with a condition that holds when the loop has ended.
package loopended

// Match gives the length of the common start of a and b, up to n.
//
//lean:requires 0 <= n && n <= len(a) && n <= len(b)
//lean:ensures 0 <= result && result <= n && (result == n || a[result] != b[result])
func Match(a, b []byte, n int) int {
	i := 0
	//lean:invariant 0 <= i && i <= n
	//lean:invariant ended() ==> i == n || a[i] != b[i]
	//lean:decreases n - i
	for i < n {
		if a[i] != b[i] {
			break
		}
		i++
	}
	return i
}

// Find has a range loop, and a condition for the passes before the end.
//
//lean:ensures 0 <= result && result <= len(a) && (result < len(a) ==> a[result] == x)
func Find(a []int, x int) int {
	r := len(a)
	//lean:invariant 0 <= r && r <= len(a)
	//lean:invariant !ended() ==> r == len(a)
	//lean:invariant ended() ==> r == len(a) || a[r] == x
	for i, v := range a {
		if v == x {
			r = i
			break
		}
	}
	return r
}

// Zero has a return too, where the condition need not hold.
//
//lean:requires 0 <= n && n <= len(a)
//lean:ensures result == -1 || 0 <= result && result <= n && (result == n || a[result] == 0)
func Zero(a []int, n int) int {
	i := 0
	//lean:invariant 0 <= i && i <= n && (ended() ==> i == n || a[i] == 0)
	//lean:decreases n - i
	for i < n {
		if a[i] == 7 {
			return -1
		}
		if a[i] == 0 {
			break
		}
		i++
	}
	return i
}

// Nested: each ended() is about its own loop. The label is one of the loop that the
// break is in.
//
//lean:requires 0 <= n && n < 100
//lean:ensures result == n
func Nested(a []int, n int) int {
	i := 0
	//lean:invariant 0 <= i && i <= n && (ended() ==> i == n)
	//lean:decreases n - i
	for i < n {
		j := 0
		//lean:invariant 0 <= j && j <= len(a) && (ended() ==> j == len(a) || a[j] == i)
		//lean:decreases len(a) - j
	inner:
		for j < len(a) {
			if a[j] == i {
				break inner
			}
			j++
		}
		i++
	}
	return i
}

// Search leaves the loop by a goto if it finds nothing: after the break, a[i] is x.
//
//lean:ensures result == -1 || 0 <= result && result < len(a) && a[result] == x
//lean:ensures result == -1 ==> forall k int :: 0 <= k && k < len(a) ==> a[k] != x
func Search(a []int, x int) int {
	i := 0
	//lean:invariant 0 <= i && i <= len(a)
	//lean:invariant forall k int :: 0 <= k && k < i ==> a[k] != x
	//lean:invariant ended() ==> i < len(a) && a[i] == x
	//lean:decreases len(a) - i
	for {
		if i >= len(a) {
			goto none
		}
		if a[i] == x {
			break
		}
		i++
	}
	return i
	//lean:invariant i == len(a)
	//lean:invariant forall k int :: 0 <= k && k < len(a) ==> a[k] != x
none:
	return -1
}

// Row leaves the inner loop for the next pass of the outer one: after the inner loop,
// no element of b is a[i].
//
//lean:ensures 0 <= result && result <= len(a)
//lean:ensures result < len(a) ==> forall k int :: 0 <= k && k < len(b) ==> b[k] != a[result]
func Row(a, b []int) int {
	i := 0
	//lean:invariant 0 <= i && i <= len(a)
	//lean:decreases len(a) - i
outer:
	for i < len(a) {
		j := 0
		//lean:invariant 0 <= j && j <= len(b)
		//lean:invariant forall k int :: 0 <= k && k < j ==> b[k] != a[i]
		//lean:invariant ended() ==> j == len(b)
		//lean:decreases len(b) - j
		for j < len(b) {
			if b[j] == a[i] {
				i++
				continue outer
			}
			j++
		}
		return i
	}
	return i
}

// Pair has jumps of the inner loop to the outer one: ended() of the outer loop is true at
// break outer, and not at continue outer.
//
//lean:ensures 0 <= result && result <= len(a)
//lean:ensures result < len(a) ==> a[result] == 0
func Pair(a, b []int) int {
	i := 0
	//lean:invariant 0 <= i && i <= len(a)
	//lean:invariant !ended() ==> forall k int :: 0 <= k && k < i ==> a[k] != 0
	//lean:invariant ended() ==> i == len(a) || a[i] == 0
	//lean:decreases len(a) - i
outer:
	for i < len(a) {
		//lean:invariant 0 <= i && i < len(a)
		//lean:invariant forall k int :: 0 <= k && k < i ==> a[k] != 0
		for _, y := range b {
			if a[i] == 0 {
				break outer
			}
			if y == a[i] {
				i++
				continue outer
			}
		}
		if a[i] == 0 {
			break
		}
		i++
	}
	return i
}
