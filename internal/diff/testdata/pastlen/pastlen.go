// Package pastlen has a slice expression that goes past the length of its slice.
package pastlen

// Past returns for n up to 4, the capacity of a[:2], and panics for more.
//
//lean:may_panic
func Past(n int) int {
	n &= 7
	a := []int{1, 2, 3, 4}
	b := a[:2]
	return len(b[:n])
}
