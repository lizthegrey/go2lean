package nodecreases

func Loop(n int) int {
	for n > 0 {
		n = 100 - 2*n
	}
	return n
}
