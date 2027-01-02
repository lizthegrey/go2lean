// Package appendnew has appends to a new slice in expressions (#1566).
package appendnew

type U struct{ s []int }

// Copy gives a copy.
//
//lean:requires len(d) < 1000
//lean:ensures len(result) == len(d)
func Copy(d []int) []int { return append([]int(nil), d...) }

// First puts x before the elements of d.
//
//lean:requires len(d) < 1000
//lean:ensures len(result) == len(d) + 1 && result[0] == x
func First(x int, d []int) []int { return append([]int{x}, d...) }

func Fields(d []int, u *U) *U {
	u.s = append([]int{}, d...)
	return &U{s: append(make([]int, 2), 1, len(d))}
}

func Bytes(s string, b []byte) []byte { return append([]byte("x"), append([]byte{}, s...)...) }

// Cond appends in the condition of a loop.
func Cond(d []int) int {
	n := 0
	//lean:decreases len(d) - n
	for n < len(append([]int{}, d...)) {
		n++
	}
	return n
}
