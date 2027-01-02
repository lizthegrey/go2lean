// Package loopinnerreject has loops with an inner loop that moves the index in a way that go2lean
// does not know.
package loopinnerreject

//lean:ensures true
func InnerBack(b []byte, k int) int {
	n := 0
	for i := 0; i < len(b); i++ {
		//lean:decreases 0
		for i < len(b) && b[i] == 1 {
			i--
		}
		n++
	}
	return n
}

//lean:ensures true
func InnerReset(b []byte, k int) int {
	n := 0
	for i := 0; i < len(b); i++ {
		//lean:decreases 0
		for ; i < len(b); i++ {
			if b[i] == 1 {
				i = 0
			}
		}
		n++
	}
	return n
}

//lean:ensures true
func InnerDeep(b []byte, k int) int {
	n := 0
	for i := 0; i < len(b); i++ {
		//lean:decreases 0
		for i < len(b) {
			for i < len(b) && b[i] == 1 {
				i++
			}
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func InnerRange(b []byte, k int) int {
	n := 0
	for i := 0; i < len(b); i++ {
		//lean:decreases 0
		for i < len(b) {
			for range 3 {
				i++
			}
		}
		n++
	}
	return n
}

//lean:ensures true
func InnerNoBound(b []byte, k int) int {
	n := 0
	for i := 0; i < len(b); i++ {
		//lean:decreases 0
		for b[i] == 1 {
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func InnerInit(b []byte, k int) int {
	n := 0
	for i := 0; i < len(b); i++ {
		//lean:decreases 0
		for i = 0; i < len(b); i++ {
			n++
		}
		n++
	}
	return n
}

//lean:ensures true
func InnerVar(b []byte, k int) int {
	n := 0
	for i := 0; i < len(b); i++ {
		//lean:decreases 0
		for i < len(b) {
			i += k + 1
		}
		n++
	}
	return n
}

//lean:ensures true
func InnerWrongWay(b []byte, k int) int {
	n := 0
	for i := 0; i < len(b); i++ {
		//lean:decreases 0
		for i > 3 {
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func InnerCut(b []byte, k int) int {
	n := 0
	for i := 0; i < len(b); i++ {
		//lean:decreases 0
		for i < len(b) {
			b = b[1:]
		}
		n++
	}
	return n
}

//lean:ensures true
func OnlyInner(b []byte) int {
	n := 0
	for i := 0; i < len(b); {
		for i < len(b) && b[i] == 1 {
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func NetZero(b []byte) int {
	n := 0
	for i := 0; i < len(b); i++ {
		if b[i] == 1 {
			i--
		}
		n++
	}
	return n
}

//lean:ensures true
func NetBack(b []byte) int {
	n := 0
	for i := 0; i < len(b); {
		i++
		if b[0] == 1 {
			i -= 3
			continue
		}
		n++
	}
	return n
}

//lean:ensures true
func LostThenStep(b []byte, k int) int {
	n := 0
	for i := 0; i < len(b); {
		if b[0] == 1 {
			i = k
		}
		i++
		n++
	}
	return n
}

//lean:ensures true
func LostInCond(b []byte, k int) int {
	n := 0
	for i := 0; i < len(b); {
		if i = k; b[0] == 1 {
			n++
		}
		i++
	}
	return n
}

//lean:ensures true
func LostInSwitch(b []byte, k int) int {
	n := 0
	for i := 0; i < len(b); {
		switch i = k; b[0] {
		case 1:
			n++
		}
		i++
	}
	return n
}

//lean:ensures true
func InnerNet(b []byte) int {
	n := 0
	for i := 0; i < len(b); i++ {
		//lean:decreases 0
		for i < len(b) {
			i += 2
			i--
		}
		n++
	}
	return n
}

//lean:ensures true
func InnerBound(b []byte) int {
	n, m := 0, 5
	for i := 0; i < len(b); i++ {
		//lean:decreases 0
		for i < m {
			i++
			m++
		}
		n++
	}
	return n
}

//lean:ensures true
func SubThenDiv(i int) int {
	for i > 0 {
		i -= 5
		i /= 2
	}
	return i
}
