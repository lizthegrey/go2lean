// Package nilassignreject has nil for a variable of a type with no model.
package nilassignreject

// Chan has a channel.
func Chan(n int, c chan int) int {
	n, c = 0, nil
	return n
}

// Shared gives p nil and writes the memory of q, which p had.
func Shared(q *[]int) int {
	p := q
	n := 0
	(*q)[0] = 1
	n = (*p)[0]
	n, p = 2, nil
	return n
}

// Both has a slice that is nil or empty: the model has one empty slice.
func Both(b bool) bool {
	n, s := 0, []int{}
	if b {
		n, s = 1, nil
	}
	return s == nil && n == 1
}
