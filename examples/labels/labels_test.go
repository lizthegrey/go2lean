package labels

import "testing"

func TestLabels(t *testing.T) {
	if got := CountIn([]int{1, 2, 3, 2}, []int{2, 3}); got != 3 {
		t.Errorf("CountIn = %d", got)
	}
	if got := Find([]int{4, 5, 6}, 6); got != 2 {
		t.Errorf("Find = %d", got)
	}
	if got := Digits(12345); got != 5 {
		t.Errorf("Digits = %d", got)
	}
	for _, c := range []struct {
		a    []int
		want int
	}{{nil, 0}, {[]int{1, 1, 0, 2, 1, 0, 0, 2}, 3}, {[]int{2, 2}, 1}, {[]int{0, 1}, 1}, {[]int{0, 0}, 0}} {
		if got := Words(c.a); got != c.want {
			t.Errorf("Words(%v) = %d, want %d", c.a, got, c.want)
		}
	}
}
