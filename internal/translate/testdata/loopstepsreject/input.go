// Package loopstepsreject has loops whose measure go2lean does not know.
package loopstepsreject

//lean:ensures true
func DivNeg(v int) int {
	n := 0
	for v != 0 {
		v /= 10
	}
	return n
}

//lean:ensures true
func DivZero(v int) int {
	n := 0
	for v >= 0 {
		v /= 10
	}
	return n
}

//lean:ensures true
func Div1(v int) int {
	n := 0
	for v > 0 {
		v /= 1
	}
	return n
}

//lean:ensures true
func Shr0(v int) int {
	n := 0
	for v > 0 {
		v >>= 0
	}
	return n
}

//lean:ensures true
func DivVar(v, k int) int {
	n := 0
	for v > 0 {
		v /= k
	}
	return n
}

//lean:ensures true
func DivMinus(v int) int {
	n := 0
	for v > -3 {
		v /= 2
	}
	return n
}

//lean:ensures true
func DivBoundVar(v, k int) int {
	n := 0
	for v > k {
		v /= 2
	}
	return n
}

//lean:ensures true
func Zero(m int) int {
	n := 0
	for i := 0; i < m; i += 0 {
		n++
	}
	return n
}

//lean:ensures true
func Neg(m int) int {
	n := 0
	for i := 0; i < m; i += -1 {
		n++
	}
	return n
}

//lean:ensures true
func Away(m int) int {
	n := 0
	for i, j := 0, m; i < j; i, j = i+1, j+1 {
		n++
	}
	return n
}

//lean:ensures true
func Swap(m int) int {
	n := 0
	for i, j := 0, m; i < j; i, j = j-1, i+1 {
		n++
	}
	return n
}

//lean:ensures true
func VarStep(m, k int) int {
	n := 0
	for i := 0; i < m; i += k {
		n++
	}
	return n
}

//lean:ensures true
func Twice(m int) int {
	n := 0
	for i := 0; i < 10; i += 2 {
		i -= 2
	}
	return n
}

//lean:ensures true
func JWrite(m int) int {
	n := 0
	for i, j := 0, m; i < j; i, j = i+1, j-1 {
		j += 2
	}
	return n
}

//lean:ensures true
func Cont(m int) int {
	n := 0
	i := 0
	for i < 10 {
		if n > 3 {
			continue
		}
		i += 2
	}
	return n
}

//lean:ensures true
func NeStep(m int) int {
	n := 0
	for i := 0; i != 10; i += 2 {
		n++
	}
	return n
}

//lean:ensures true
func Mul(m int) int {
	n := 0
	for i := 1; i < 100; i *= 2 {
		n++
	}
	return n
}

//lean:ensures true
func SelfBound(m int) int {
	n := 0
	for i, j := 0, m; i < j-1; i, j = i+1, j-1 {
		n++
	}
	return n
}

//lean:ensures true
func OpAssign(i int) int {
	for i < 100 {
		i *= i + 1
	}
	return i
}

//lean:ensures true
func DivNotZero(v uint) uint {
	for v != 3 {
		v /= 2
	}
	return v
}

//lean:ensures true
func Float(v float64) float64 {
	for v > 9 {
		v /= 2
	}
	return v
}

//lean:ensures true
func SameTwice(i int) int {
	for i < 100 {
		i, i = i+1, i-2
	}
	return i
}

//lean:ensures true
func OtherVar(i, j int) int {
	for ; i < 100; i, j = j+1, j+1 {
	}
	return i
}

//lean:ensures true
func SumBound(m int) int {
	n := 0
	for i, j := 0, m; i < j+m; i, j = i+1, j-1 {
		n++
	}
	return n
}
