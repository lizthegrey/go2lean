// Package overlapcall has calls that write one argument, where another
// argument shares no memory with it (issue #1545).
package overlapcall

import "slices"

func id(a []int) []int { return a }

func second(a, b []int) []int { return b }

func first(a []int) []int { return []int{a[0]} }

//lean:requires len(a) > 0 && len(b) > 0
//lean:weak the test is about the arguments
func set(a, b []int) int {
	a[0] = 5
	return b[0]
}

func Fresh(n int) int {
	a := []int{1, n}
	return set(a, first(a))
}

func Clone(n int) int {
	a := []int{1, n}
	return set(a, slices.Clone(a))
}

func Other(n int) int {
	a, b := []int{1, n}, []int{2, n}
	return set(a, id(b))
}

func Second(n int) int {
	a, b := []int{1, n}, []int{2, n}
	return set(a, second(a, b))
}
