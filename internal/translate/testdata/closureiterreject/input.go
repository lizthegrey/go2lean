package closureiterreject

import "iter"

// deaf does not stop when yield gives false: Go panics then.
func deaf(n int) iter.Seq[int] {
	return func(yield func(int) bool) {
		//lean:decreases n - i
		for i := 0; i < n; i++ {
			yield(i)
		}
	}
}

//lean:ensures true
func Break(n int) int {
	s := 0
	for x := range deaf(n) {
		s += x
		if x == 1 {
			break
		}
	}
	return s
}

var kept func(int) bool

// keep keeps yield: Go panics if it is called after the loop.
func keep(yield func(int) bool) { kept = yield }

//lean:ensures true
func Kept() int {
	s := 0
	for x := range keep {
		s += x
	}
	return s
}

func later(yield func(int) bool) {
	defer yield(1)
}

//lean:ensures true
func Later() int {
	s := 0
	for x := range later {
		s += x
	}
	return s
}

//lean:ensures true
func Param(seq iter.Seq[int]) int {
	s := 0
	for x := range seq {
		s += x
	}
	return s
}

func each[T any](xs []T) iter.Seq[T] {
	return func(yield func(T) bool) {
		for _, x := range xs {
			if !yield(x) {
				return
			}
		}
	}
}

//lean:ensures true
func Generic(xs []int) int {
	s := 0
	for x := range each(xs) {
		s += x
	}
	return s
}
