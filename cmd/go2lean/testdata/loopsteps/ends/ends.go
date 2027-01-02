// Package ends has loops that end, with the measures of go2lean.
package ends

//lean:requires len(s) < 1000
//lean:ensures true
func Up2req(s []byte) int {
	n := 0
	for i := 0; i < len(s); i += 2 {
		n++
	}
	return n
}

//lean:ensures true
func UpConst() int {
	n := 0
	for i := 0; i < 32; i += 2 {
		n++
	}
	return n
}

//lean:ensures true
func UpPlain() int {
	n := 0
	for i := 0; i <= 32; i = i + 3 {
		n++
	}
	return n
}

//lean:ensures true
func Down2(s []byte) int {
	n := 0
	for i := len(s) - 1; i >= 0; i -= 2 {
		n++
	}
	return n
}

//lean:ensures true
func Down2gt(m int) int {
	n := 0
	for i := m; i > 0; i -= 2 {
		n++
	}
	return n
}

//lean:ensures true
func Down2low(m int) int {
	n := 0
	for i := m; i > -5; i -= 2 {
		n++
	}
	return n
}

//lean:ensures true
func Rev(s []byte) int {
	n := 0
	for i, j := 0, len(s)-1; i < j; i, j = i+1, j-1 {
		n++
	}
	return n
}

//lean:ensures true
func RevDown(m int) int {
	n := 0
	for i, j := m, 0; i > j; i, j = i-1, j+1 {
		n++
	}
	return n
}

//lean:ensures true
func TwoVar(m int) int {
	n := 0
	for i, j := m, 0; i >= 0; i, j = i-1, j+1 {
		n = j
	}
	return n
}

//lean:ensures true
func Div(v uint64) int {
	n := 0
	for v != 0 {
		n++
		v /= 10
	}
	return n
}

//lean:ensures true
func DivEq(v uint8) int {
	n := 0
	for v != 0 {
		n++
		v = v / 10
	}
	return n
}

//lean:ensures true
func DivS(v int) int {
	n := 0
	for v > 9 {
		n++
		v /= 10
	}
	return n
}

//lean:ensures true
func DivGe(v int) int {
	n := 0
	for v >= 1 {
		n++
		v /= 2
	}
	return n
}

//lean:ensures true
func Shr(v uint64) int {
	n := 0
	for v != 0 {
		n++
		v >>= 1
	}
	return n
}

//lean:ensures true
func ShrS(v int32) int {
	n := 0
	for ; v > 0; v >>= 4 {
		n++
	}
	return n
}

//lean:ensures true
func SubU(v uint64) int {
	n := 0
	for v >= 100 {
		n++
		v -= 100
	}
	return n
}

//lean:ensures true
func Body2(m int) int {
	n := 0
	i := 0
	for i < 100 && n < m {
		n++
		i += 7
	}
	return n
}

// Digits, Halves and Thirds divide a signed number, also a negative one, until it is 0.
//
//lean:ensures result == 0
func Digits(v int64) int64 {
	for v != 0 {
		v /= 10
	}
	return v
}

//lean:ensures true
func Halves(v int) byte {
	var c byte
	for n := v; n != 0; n = n / 2 {
		c++
	}
	return c
}

//lean:ensures result == 0
func Thirds(v int8) int8 {
	for v != 0 {
		v /= 3
	}
	return v
}

//lean:ensures true
func Hundreds(v int16, w int32) int32 {
	n := int32(0)
	for v != 0 {
		n++
		v /= 100
	}
	for w != 0 && n < 100 {
		n++
		w /= 1000
	}
	return n
}

// Name counts with a variable that has the name abs.
//
//lean:ensures true
func Name(n int) int {
	s := 0
	for abs := n; abs > 0; abs-- {
		s = abs
	}
	return s
}
