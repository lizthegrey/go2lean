package p

// The code writes the memory of a through b in the second pass, which only
// the goto makes.
//
//lean:requires len(a) > 0
//lean:ensures true
func Share(a []int) int {
	var b []int
	n := 0
	//lean:decreases 1 - n
again:
	if n > 0 {
		b[0] = 5
		return a[0]
	}
	b = a
	n++
	goto again
}

// A label in an inner block.
//
//lean:ensures true
func Inner(n int) int {
	if n > 0 {
		//lean:decreases n
	again:
		n--
		if n > 0 {
			goto again
		}
	}
	return n
}

// A variable from one label to the next.
//
//lean:ensures true
func Declared(n int) int {
	//lean:decreases n
one:
	m := n
	if n > 5 {
		n--
		goto one
	}
	//lean:decreases n
two:
	if n > m {
		n--
		goto two
	}
	return m
}

//lean:ensures true
func NoMeasure(n int) int {
again:
	if n > 0 {
		n--
		goto again
	}
	return n
}

// An invariant that no jump needs, and a measure on a label that starts no
// loop.
//
//lean:ensures true
func Unused(a []int, n int) int {
	if n > 0 {
		goto end
	}
	n++
	//lean:invariant n == 7
end:
	for range a {
		if n > 0 {
			goto last
		}
	}
	n++
	//lean:decreases n
last:
	return n
}

//lean:ensures true
func Switch(n int) int {
sw:
	switch n {
	case 1:
		for range n {
			break sw
		}
	}
	return n
}

//lean:ensures true
func Post(a []int) int {
	n := [1]int{}
outer:
	//lean:decreases len(a) - n[0]
	for n[0] = 0; n[0] < len(a); n[0]++ {
		for _, v := range a {
			if v > 0 {
				continue outer
			}
		}
	}
	return n[0]
}

func apply(f func() int) int { return f() }

//lean:ensures true
func Lit() int {
	return apply(func() int {
		n := 3
	again:
		if n > 0 {
			n--
			goto again
		}
		return n
	})
}

//lean:may_block
//lean:ensures true
func Blocks(n int) int {
again:
	if n != 0 {
		n -= 2
		goto again
	}
	return n
}

// The break leaves the switch, so the code goes on after the block.
//
//lean:ensures true
func Break(n int) int {
	switch {
	case n > 0:
		//lean:decreases n
	again:
		n--
		if n == 5 {
			break
		}
		if n > 0 {
			goto again
		}
		return 1
	}
	return n
}
