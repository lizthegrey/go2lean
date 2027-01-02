// Package stablesort has a stable sort with a less function that is not an
// order, so the result depends on the pairs that Go compares (issue #1743).
package stablesort

import "sort"

// Cyclic sorts [1 2 3] with 1 < 2, 2 < 3 and 3 < 1. Go gives [1 2 3], and a
// merge sort gives [3 1 2].
//
//lean:ensures true
func Cyclic() []int {
	a := []int{1, 2, 3}
	sort.SliceStable(a, func(i, j int) bool { return a[i]%3+1 == a[j] })
	return a
}
