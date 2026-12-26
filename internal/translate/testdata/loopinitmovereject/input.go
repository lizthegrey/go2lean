// Package loopinitmovereject has copies of a slice that is declared in the
// Init of a for statement. Each pass starts with the value of the pass
// before, so the copy and the slice name the same memory in a later pass
// (issue #1203).
package loopinitmovereject

func fill(b []int) { b[0]++ }

// Move gives 3 in Go.
func Move() int {
	r := 0
	//lean:decreases 3 - i
	for s, i := []int{0}, 0; i < 3; i++ {
		t := s
		fill(t)
		r = t[0]
	}
	return r
}

// Assign gives 3 in Go.
func Assign() int {
	var t []int
	r := 0
	//lean:decreases 3 - i
	for s, i := []int{0}, 0; i < 3; i++ {
		t = s
		t[0]++
		r = t[0]
	}
	return r
}
