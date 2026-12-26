package p

// Labels, goto, and break and continue with a label.

// A continue of the outer loop runs its post statement.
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

// A break of the outer loop, also from a switch, and a continue in a for
// loop with a post statement.
//
//lean:ensures 0 <= result && result <= len(a)
func First(a, b []int) int {
	pos := 0
outer:
	//lean:invariant 0 <= pos && pos <= len(a) && 0 <= i && i <= len(a)
	//lean:decreases len(a) - i
	for i := 0; i < len(a); i++ {
		if a[i] == 0 {
			continue
		}
		//lean:invariant 0 <= pos && pos <= len(a) && 0 <= j
		//lean:decreases len(b) - j
		for j := 0; j < len(b); j++ {
			switch b[j] {
			case a[i]:
				pos = i
				break outer
			case 1:
				continue outer
			}
		}
	}
	return pos
}

// A goto to a later label skips the statements between.
//
//lean:ensures n > 0 ==> result == n
//lean:ensures n <= 0 ==> result == 0
func Skip(n int) int {
	r := 0
	if n <= 0 {
		goto end
	}
	r = n
end:
	return r
}

// A goto out of a loop: the invariant of the label holds there.
//
//lean:ensures 0 <= result && result <= len(a)
func FindOr(a []int, x int) int {
	pos := 0
	//lean:invariant pos == 0
	for i, v := range a {
		if v == x {
			pos = i
			goto found
		}
	}
	return len(a)
	//lean:invariant 0 <= pos && pos < len(a)
found:
	return pos
}

// A goto back makes a loop.
//
//lean:requires n >= 0
//lean:ensures result == 0
func Down(n int) int {
	//lean:invariant n >= 0
	//lean:decreases n
again:
	if n > 0 {
		n--
		goto again
	}
	return n
}

// Two labels in the body of a loop, as in the search of lz4.
//
//lean:ensures 0 <= result && result <= len(a)
func Search(a []int) int {
	pos, n := 0, 0
	//lean:invariant 0 <= pos && pos <= len(a) && 0 <= n && n <= pos && i == pos
	//lean:decreases len(a) - pos
	for i := 0; i < len(a); i = pos {
		if a[i] == 0 {
			pos++
			continue
		}
		m := 1
		//lean:invariant 0 <= pos && pos < len(a) && 0 <= n && n <= pos && pos == entry(pos) && 1 <= m && m <= 9
		//lean:decreases 20 - 2*m
	one:
		if m < 5 {
			m += 2
			goto one
		}
		//lean:invariant 0 <= pos && pos < len(a) && 0 <= n && n <= pos && pos == entry(pos) && 5 <= m && m <= 9
		//lean:decreases 20 - 2*m
	two:
		if m == 6 {
			m++
			goto two
		}
		if a[i] == 2 {
			break
		}
		pos++
		n++
	}
	return n
}

// Names of Lean and of the model: a variable from in entry(x), and a
// variable done, which is not the done of the model's invariants.
//
//lean:requires from >= 0 && len(a) < 1000
//lean:ensures result ==> len(a) > from
func From(a []int, from int) bool {
	done := false
	i := from
	//lean:invariant from == entry(from) && i >= from && (done ==> len(a) > from)
	//lean:decreases len(a) - i
	for i < len(a) {
		if a[i] == 0 {
			done = true
			break
		}
		i++
	}
	return done
}

// The inner loop goes on with a loop that has no measure.
//
//lean:may_block
//lean:ensures result == 0
func Poll(n int, a []int) int {
outer:
	for n != 0 {
		for _, v := range a {
			if v == n {
				n /= 2
				continue outer
			}
		}
		n -= 2
	}
	return n
}
