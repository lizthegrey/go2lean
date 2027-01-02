// Package endless has programs with no end of reachable states.
package endless

import "sync/atomic"

// Counts has small states: a counter with one more in each.
//
//lean:system
func Counts() {
	var n int64
	for {
		atomic.AddInt64(&n, 1)
	}
}

// Grows has states that get larger: a slice with one more element in each.
//
//lean:system
func Grows() {
	ch := make(chan int, 1)
	var s []int
	for {
		x := len(s)
		ch <- x
		y := <-ch
		s = append(s, y)
	}
}
