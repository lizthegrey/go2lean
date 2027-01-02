// Package recur has a recursive function with a match on the results of a call.
//
//lean:import Measure
package recur

// left is a definition of the Lean module.
//
//lean:def Measure.left n.toInt i.toInt
func left(n, i int) int {
	if n < i {
		return 0
	}
	return n - i
}

// Find copies a short input to a longer one and calls itself, and looks for x.
//
//lean:requires len(b) <= 8
//lean:ensures result >= -1 && left(0, 0) == 0
//lean:decreases 8 - len(b)
func Find(b []byte, x byte) int {
	if len(b) < 8 {
		c := make([]byte, 8)
		copy(c, b)
		n := Find(c, x)
		if n >= len(b) {
			return -1
		}
		return n
	}
	//lean:invariant 0 <= i && i <= len(b)
	//lean:decreases len(b) - i
	for i := 0; i < len(b); i++ {
		if b[i] == x {
			return i
		}
	}
	return -1
}
