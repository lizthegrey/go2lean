// Package loopdividereject has loops that go2lean supplies no measure for, as they can run
// without an end or divide by a number that is not a constant.
package loopdividereject

// Shift stays at -1 for a negative n.
//
//lean:ensures true
func Shift(n int) int {
	for n != 0 {
		n >>= 1
	}
	return n
}

// One stays at 0.
//
//lean:ensures true
func One(n int) int {
	for n != 1 {
		n /= 2
	}
	return n
}

// ByOne does not change n.
//
//lean:ensures true
func ByOne(n int) int {
	for n != 0 {
		n /= 1
	}
	return n
}

// ByMinus changes only the sign, for k = -1.
//
//lean:ensures true
func ByMinus(n int) int {
	for n != 0 {
		n /= -1
	}
	return n
}

// Var divides by a variable.
//
//lean:ensures true
func Var(n, k int) int {
	for n != 0 {
		n /= k
	}
	return n
}

// Again changes n in another way too.
//
//lean:ensures true
func Again(n int) int {
	for n != 0 {
		n /= 2
		if n == 1 {
			n = 7
		}
	}
	return n
}

// Skip does not divide on each path.
//
//lean:ensures true
func Skip(n int) int {
	for n != 0 {
		if n == 5 {
			continue
		}
		n /= 2
	}
	return n
}
