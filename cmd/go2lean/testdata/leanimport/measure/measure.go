// Package measure has loops and a match on any whose model needs no import.
//
//lean:import Measure
package measure

// left is what Count has left to do.
//
//lean:def Measure.left n.toInt i.toInt
func left(n, i int) int {
	if n < i {
		return 0
	}
	return n - i
}

// Count counts to n.
//
//lean:requires n >= 0
//lean:ensures result == n
func Count(n int) int {
	i := 0
	//lean:invariant 0 <= i && i <= n
	//lean:decreases left(n, i)
	for i < n {
		i++
	}
	return i
}

// Len is the length of a string.
//
//lean:ensures result >= 0
func Len(x any) int {
	if s, ok := x.(string); ok {
		return len(s)
	}
	return 0
}
