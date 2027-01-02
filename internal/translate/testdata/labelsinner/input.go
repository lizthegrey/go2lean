// Package labelsinner has labels in inner blocks that the code jumps back to.
package labelsinner

// Object is the loop over the keys of an object, as in tidwall/gjson.
//
//lean:requires i >= 0 && i <= len(b)
//lean:ensures ok ==> out > i
func Object(b []byte, i int) (out int, ok bool) {
	//lean:invariant i >= old(i) && i <= len(b)
	//lean:decreases len(b) - i
	for ; i < len(b); i++ {
		switch b[i] {
		default:
			return i, false
		case ' ':
			continue
		case '}':
			return i + 1, true
		case '"':
			//lean:invariant i >= old(i) && i < len(b)
			//lean:decreases len(b) - i
		key:
			i++
			if i >= len(b) {
				return i, false
			}
			if b[i] == '}' {
				return i + 1, true
			}
			//lean:invariant i >= entry(i) && i <= len(b)
			//lean:decreases len(b) - i
			for ; i < len(b); i++ {
				switch b[i] {
				default:
					return i, false
				case ' ':
					continue
				case '"':
					goto key
				}
			}
			return i, false
		}
	}
	return i, false
}

// Continue goes on with the outer loop from the block.
func Continue(b []byte) int {
	n := 0
	//lean:invariant 0 <= i
	//lean:decreases len(b) - i
	for i := 0; i < len(b); i++ {
		if b[i] > 100 {
			k := int(b[i])
			//lean:decreases k
		again:
			n++
			if k > 200 {
				k -= 30
				goto again
			}
			if k > 150 {
				continue
			}
			if k > 120 {
				break
			}
			return n
		}
		n += 10
	}
	return -n
}

// Two has two labels in a block, and a jump to each.
func Two(n int, up bool) int {
	n %= 50
	if up {
		s := 0
		//lean:decreases n
	one:
		s++
		if n > 40 {
			n--
			goto one
		}
		//lean:decreases n
	two:
		s += 100
		if n > 35 {
			n -= 3
			goto one
		}
		if n > 30 {
			n--
			goto two
		}
		return s
	}
	return n
}

// Nested has a label in a block of the block of a label.
func Nested(a, b int) int {
	a, b = a%6, b%6
	if a < 0 {
		a = -a
	}
	s := 0
	//lean:invariant 0 <= a
	//lean:decreases a
outer:
	s++
	if b > 2 {
		c := b
		//lean:invariant a == entry(a)
		//lean:decreases c
	inner:
		s += 10
		if c > 3 {
			c--
			goto inner
		}
		if a > 0 {
			a--
			goto outer
		}
		return s
	}
	return -s
}

// Out has a goto from the block to a later label outside it.
func Out(n int) int {
	n %= 20
	if n > 3 {
		//lean:invariant n > 3
		//lean:decreases n
	again:
		n -= 2
		if n > 10 {
			goto again
		}
		if n == 9 {
			goto end
		}
		return n
	} else {
		n = 7
	}
	n++
end:
	return n * 100
}
