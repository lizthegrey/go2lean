// Package lifted has a concurrent program below function literals that go2lean makes
// functions (#1963).
package lifted

import "iter"

func grow(c int) int {
	func() { c += 3 }()
	return c
}

//lean:system
func FirstOK() {
	ch := make(chan int, 1)
	ch <- 1
	n := <-ch
	if n == 2 {
		return
	}
	n++
}

func each(xs []int) int {
	sum := 0
	add := func(x int) { sum += x }
	for _, x := range xs {
		add(x)
	}
	return sum
}

//lean:system
func SecondOK() {
	ch := make(chan int, 1)
	go func() { ch <- 4 }()
	n := <-ch
	if n == 4 {
		n = 6
		return
	}
	n = 9
}

func upto(n int) iter.Seq[int] {
	return func(yield func(int) bool) {
		for i := 0; i < n; i++ {
			if !yield(i) {
				return
			}
		}
	}
}

// sum has other lines in the new text.
func sum(n int) int {
	s := 0
	for x := range upto(n) {
		if x == 7 {
			return -1
		}
		s += x
	}
	return s
}

//lean:system
func ThirdOK() {
	ch := make(chan int, 1)
	go func() { ch <- 4 }()
	n := <-ch
	if n == 4 {
		n = 6
		return
	}
	n = 9
}

//lean:system
func LineOK() { n := 1; _ = n; return }
