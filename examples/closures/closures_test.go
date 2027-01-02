package closures

import "testing"

func TestTens(t *testing.T) {
	for _, n := range []int{0, 1, 7, 100} {
		if got := Tens(n); got != 10*n {
			t.Errorf("Tens(%d) = %d", n, got)
		}
	}
}
