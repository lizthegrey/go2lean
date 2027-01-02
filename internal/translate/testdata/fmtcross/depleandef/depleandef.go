package depleandef

// Pos is a definition for contracts.
//
//lean:def 0 ≤ n.toInt
func Pos(n int) bool { return n >= 0 }

//lean:ensures true
func Abs(n int) int {
	if n < 0 {
		return -n
	}
	return n
}
