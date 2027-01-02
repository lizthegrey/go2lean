package decreasesconst

// A constant measure is for a loop with at most one iteration: here the
// contract says that the loop has none. The model has the constant as a Nat.

//lean:requires n == 0
//lean:ensures result == 0
func Down(n int) int {
	//lean:invariant n == 0
	//lean:decreases 0
	for n != 0 {
		n = n / 2
	}
	return n
}
