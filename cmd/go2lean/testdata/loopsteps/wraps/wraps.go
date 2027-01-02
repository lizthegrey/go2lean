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
