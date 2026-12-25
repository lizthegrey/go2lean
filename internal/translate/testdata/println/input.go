// Package println prints with the builtins print and println.
package println

type level int

// Check prints before an error.
//
//lean:ensures result == (n <= 9)
func Check(n int) bool {
	if n > 9 {
		println("Invalid level:", n, level(n), 'x', 1.5, true)
		return false
	}
	return true
}

// At evaluates the arguments, which can panic, from left to right.
//
//lean:requires 0 <= i && i < len(s) && d != 0
//lean:ensures result == i
func At(s []byte, i, d int) int {
	if i > 0 {
		print(s[i], " ", i/d, next(i), "\n")
	}
	println()
	return i
}

func next(i int) int { return i ^ 1 }
