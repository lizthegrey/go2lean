// Package loopdivide has loops that divide a signed number until it is 0: go2lean supplies
// the absolute value of the number as the measure.
package loopdivide

//lean:ensures true
func Digits(n int64) int {
	d := 0
	for n != 0 {
		n /= 10
		d++
	}
	return d
}

// Post has the step in the post statement, and a condition with two parts.
//
//lean:ensures true
func Post(v int, stop bool) byte {
	var c byte
	for n := v; !stop && n != 0; n = n / 2 {
		c++
	}
	return c
}

// Counts has a part that counts, so its measure is 200 - d.
//
//lean:ensures true
func Counts(n int) int {
	d := 0
	for n != 0 && d < 200 {
		d, n = d+1, n/10
	}
	return d
}

// Scans has a part that scans, so its measure is 9 - d.
//
//lean:ensures true
func Scans(n int) int {
	d := 0
	for n != 0 && d < 9 {
		n /= 10
		d++
	}
	return d
}

type Small int8

//lean:ensures result == 0
func Named(n Small) Small {
	for n != 0 {
		n /= 3
	}
	return n
}

// Sum has the step between other statements.
//
//lean:ensures true
func Sum(n int32) int32 {
	s := int32(0)
	for n != 0 {
		s += n % 10
		n /= 10
		if s > 100 {
			break
		}
	}
	return s
}

// Name has variables with the name abs: one counts, and one is divided.
//
//lean:requires n >= 0
//lean:ensures true
func Name(n int) int {
	s := 0
	for abs := n; abs > 0; abs-- {
		s = abs
	}
	for abs := n; abs != 0; abs /= 10 {
		s = abs
	}
	return s
}
