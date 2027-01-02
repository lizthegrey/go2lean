// Package loopscanreject has loops with a path to the next pass that goes no step forward, or
// where go2lean does not know.
package loopscanreject

//lean:ensures true
func NoStepPath(b []byte) int {
	n := 0
	i := 0
	for i < len(b) {
		if b[i] == 1 {
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func ContinueFirst(b []byte) int {
	n := 0
	i := 0
	for i < len(b) {
		if b[0] == 1 {
			continue
		}
		i++
		n++
	}
	return n
}

//lean:ensures true
func BreakSkips(b []byte) int {
	n := 0
	i := 0
	for i < len(b) {
		switch b[0] {
		case 1:
			if len(b) > 3 {
				break
			}
			i++
		default:
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func NoDefault(b []byte) int {
	n := 0
	i := 0
	for i < len(b) {
		switch b[0] {
		case 1:
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func Backward(b []byte) int {
	n := 0
	i := 0
	for i < len(b) {
		if b[0] == 1 {
			i++
		} else {
			i--
		}
		n++
	}
	return n
}

//lean:ensures true
func Both(b []byte) int {
	n := 0
	i := 0
	for i < len(b) {
		i += 2
		i -= 2
		n++
	}
	return n
}

//lean:ensures true
func Assigned(b []byte) int {
	n := 0
	i := 0
	for i < len(b) {
		if b[0] == 1 {
			i = 0
		} else {
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func InnerLoop(b []byte) int {
	n := 0
	i := 0
	for i < len(b) {
		for j := 0; j < 3; j++ {
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func Grows(b []byte) int {
	n := 0
	i := 0
	for i < len(b) {
		if b[0] == 1 {
			b = append(b, 1)
		}
		i++
		n++
	}
	return n
}

//lean:ensures true
func CutZero(b []byte) int {
	n := 0

	for len(b) > 0 {
		b = b[0:]
		n++
	}
	return n
}

//lean:ensures true
func CutVar(b []byte, k int) int {
	n := 0

	for len(b) > 0 {
		b = b[k:]
		n++
	}
	return n
}

//lean:ensures true
func CutTo(b []byte) int {
	n := 0

	for len(b) > 0 {
		b = b[:1]
		n++
	}
	return n
}

//lean:ensures true
func CutOther(b, c []byte) int {
	n := 0

	for len(b) > 0 {
		b = c[1:]
		n++
	}
	return n
}

//lean:ensures true
func CutOrNot(b []byte) int {
	n := 0

	for len(b) > 0 {
		if b[0] == 1 {
			b = b[1:]
		}
		n++
	}
	return n
}

//lean:ensures true
func CutGrow(b []byte) int {
	n := 0

	for len(b) > 0 {
		b = b[1:]
		b = append(b, 1)
		n++
	}
	return n
}

//lean:ensures true
func LabelInner(b []byte) int {
	n := 0

loop:
	for len(b) > 0 {
		for j := 0; j < 3; j++ {
			if j == int(b[0]) {
				continue loop
			}
		}
		b = b[1:]
		n++
	}
	return n
}

//lean:ensures true
func Shadow(b []byte) int {
	n := 0

	for len(b) > 0 {
		if b[0] == 1 {
			b := b
			b = b[1:]
			_ = b
		} else {
			b = b[1:]
		}
		n++
	}
	return n
}

//lean:ensures true
func Fall(b []byte) int {
	n := 0
	i := 0
	for i < len(b) {
		switch b[0] {
		case 1:
			fallthrough
		default:
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func EmptyCase(b []byte) int {
	n := 0
	i := 0
	for i < len(b) {
		switch b[0] {
		case 1:
		default:
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func IfBreakInCase(b []byte) int {
	n := 0
	i := 0
	for i < len(b) {
		switch b[0] {
		case 1:
			if len(b) > 2 {
				if len(b) > 3 {
					break
				}
			}
			i++
		default:
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func BoundMoves(b []byte, m int) int {
	n := 0
	for i := 0; i < m; {
		if b[0] == 1 {
			i, m = i+1, m+1
		} else {
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func CutInner(b []int) int {
	n := 0
	for len(b) > 0 {
		b := []int{1, 2}
		b = b[1:]
		n += len(b)
	}
	return n
}

//lean:ensures true
func CutThree(b []byte) int {
	n := 0
	for len(b) > 0 {
		b = b[1:2:3]
		n++
	}
	return n
}

//lean:ensures true
func CutPlusVar(b []byte, k, l int) int {
	n := 0
	for len(b) > 0 {
		b = b[k+l:]
		n++
	}
	return n
}

//lean:ensures true
func CutTimes(b []byte) int {
	n := 0
	for len(b) > 0 {
		b = b[:len(b)*1]
		n++
	}
	return n
}

//lean:ensures true
func CutLenOther(b, c []byte) int {
	n := 0
	for len(b) > 0 {
		b = b[:len(c)-1]
		n++
	}
	return n
}

//lean:ensures true
func PostGrows(b []byte) int {
	n := 0
	for ; len(b) > 0; b = append(b, 1) {
		b = b[1:]
		n++
	}
	return n
}

//lean:ensures true
func NoStep(b []byte, m int) int {
	n := 0
	for i := 0; i < m; {
		n += i
	}
	return n
}

//lean:ensures true
func SwitchInType(b []byte, x any) int {
	i := 0
	for i < len(b) {
		switch x.(type) {
		case int:
			continue
		}
		i++
	}
	return i
}

func next(b *[]byte) bool { *b = append(*b, 1); return true }

//lean:ensures true
func CondGrows(b []byte) int {
	n := 0
	for len(b) > 0 && next(&b) {
		b = b[1:]
		n++
	}
	return n
}
