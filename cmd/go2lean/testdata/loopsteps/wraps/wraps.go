// Package wraps has loops that do not end for some inputs, because the step wraps.
package wraps

//lean:ensures true
func WrapLen(s []struct{}) int {
	n := 0
	for i := 0; i < len(s); i += 2 {
		n++
	}
	return n
}

//lean:ensures true
func WrapN(m int) int {
	n := 0
	for i := 0; i < m; i += 3 {
		n++
	}
	return n
}

//lean:ensures true
func WrapU8() int {
	n := 0
	for i := uint8(0); i < 255; i += 2 {
		n++
	}
	return n
}

//lean:ensures true
func WrapLe() int {
	n := 0
	for i := uint8(0); i <= 254; i += 5 {
		n++
	}
	return n
}

//lean:ensures true
func WrapDown(v uint8) int {
	n := 0
	for v > 0 {
		n++
		v -= 2
	}
	return n
}

//lean:ensures true
func WrapMin(v int8) int {
	n := 0
	for v >= -128 {
		n++
		v -= 3
	}
	return n
}

//lean:ensures true
func WrapDownN(v, w uint) int {
	n := 0
	for v > w {
		n++
		v -= 2
	}
	return n
}

//lean:ensures true
func WrapPaths(m int) int {
	n := 0
	for i := 0; i < m; {
		if n > 3 {
			i += 2
		} else {
			i++
		}
		n++
	}
	return n
}

// CutNothing does not end for k = -1, as b[k+1:] is b.
//
//lean:may_panic
//lean:ensures true
func CutNothing(b []byte, k int) int {
	n := 0
	for len(b) > 0 {
		b = b[k+1:]
		n++
	}
	return n
}

//lean:ensures true
func Twice(x []struct{}) {
	i := 0
	for i < len(x) {
		i++
		i++
	}
}

//lean:ensures true
func TwiceWithPost(x []struct{}) {
	for i := 0; i < len(x); i++ {
		i++
	}
}

//lean:ensures true
func InnerPast(b []struct{}) int {
	n := 0
	for i := 0; i < len(b); i++ {
		for i < len(b) {
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func InnerWrap(m uint8) int {
	n := 0
	for i := uint8(0); i < 250; i++ {
		for i < m {
			i += 5
		}
		n++
	}
	return n
}

//lean:ensures true
func InnerWrapDown(m uint8) int {
	n := 0
	for i := m; i > 3; i -= 2 {
		for i > 1 {
			i -= 1
		}
		n++
	}
	return n
}
