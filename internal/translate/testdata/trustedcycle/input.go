package trustedcycle

// The cycles of trustedcyclereject where each literal runs before the function
// returns.

type Q struct{ N int }

//lean:trusted
//lean:requires q != nil
//lean:ensures true
func Run(q *Q) {
	var a, b func()
	a = func() {
		if q.N > 9 {
			b()
		}
	}
	b = func() {
		q.N = 7
		if q.N > 9 {
			a()
		}
	}
	a()
}

//lean:trusted
//lean:requires q != nil
//lean:ensures true
func Swap(q *Q) {
	a, b := func() { q.N++ }, func() { q.N-- }
	for range 3 {
		a, b = b, a
		a()
	}
}
