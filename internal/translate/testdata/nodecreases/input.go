package nodecreases

func Loop(n int) int {
	for n > 0 {
		n /= 2
	}
	return n
}
