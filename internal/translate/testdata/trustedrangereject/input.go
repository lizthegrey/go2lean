// Package trustedrangereject has //lean:trusted functions that write a slice, and
// that keep a part of a slice or use it in a way that a caller can see.
package trustedrangereject

// advance writes a[1] of the caller. Its contract is about the new a.
//
//lean:trusted
//lean:requires len(a) == 4
//lean:ensures len(a) == 4 && a[0] == 5
func advance(a []int) {
	a = a[1:]
	a[0] = 5
}

//lean:requires len(a) == 4 && a[0] == 0
//lean:ensures result == 5
func Advance(a []int) int {
	advance(a)
	return a[0]
}

// last gives a slice of its parameter to the caller.
//
//lean:trusted
//lean:requires len(a) == 2
//lean:ensures len(a) == 2
func last(a [][]int) (r []int) {
	a[0] = nil
	for _, e := range a[1:] {
		r = e
	}
	return
}

//lean:requires len(a) == 2
//lean:ensures true
func Last(a [][]int) int {
	return len(last(a))
}

// Copy has a model, in which the loop reads a copy of the part.
//
//lean:requires len(a) == 4
//lean:ensures true
func Copy(a []int) {
	//lean:invariant len(a) == 4
	for i, v := range a[1:] {
		a[i+1] = v + a[i]
	}
}
