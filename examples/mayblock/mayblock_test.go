package mayblock

import (
	"testing"
	"time"
)

func TestCollatz(t *testing.T) {
	for n := 1; n < 100; n++ {
		if got := Collatz(n); got != 1 {
			t.Errorf("Collatz(%d) = %d", n, got)
		}
	}
}

func TestProbe(t *testing.T) {
	xs := []int{5, 3, 8, 1, 9}
	if got := Probe(xs, 2, 3); got != 1 {
		t.Errorf("Probe = %d", got)
	}
	if got := First(xs, 8); got != 1 {
		t.Errorf("First = %d", got)
	}
	if got := First([]int{4}, 4); got != 4 {
		t.Errorf("First of one element = %d", got)
	}
}

func TestWait(t *testing.T) {
	var g Gate
	go func() {
		time.Sleep(time.Millisecond)
		g.v.Store(7)
	}()
	if got := g.Wait(); got != 7 {
		t.Errorf("Wait = %d", got)
	}
}
