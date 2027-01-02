package initcap

var n int

// The model of init fails at a slice past its length, and Go does not: n is 3.
// So the value of n in the model is unknown, and the contract of N, which is
// false, has no proof.
func init() {
	s := make([]int, 1, 4)
	n = len(s[:3])
}

//lean:ensures result == 0
func N() int { return n }
