// Package fullslice has slices with no room past their length, where Go panics for an
// upper bound that is more than the length.
package fullslice

//lean:requires e != nil
//lean:ensures e != nil && *e == (old(*e) || panicking())
func recoverBlock(e *bool) {
	if recover() != nil {
		*e = true
	}
}

// Store copies src into dst at i, and tells if it does not fit.
//
//lean:requires 0 <= i && i <= 1000 && len(src) <= 1000
//lean:ensures len(dst) == len(old(dst)) && bad == (i+len(src) > len(dst))
func Store(dst, src []byte, i int) (bad bool) {
	defer recoverBlock(&bad)
	dst = dst[:len(dst):len(dst)]
	store(i, dst, src)
	return false
}

// store gets such a slice from its caller, and gives it to fill.
//
//lean:requires 0 <= i && i <= 1000 && len(src) <= 1000
//lean:on_panic i+len(src) > len(dst)
//lean:ensures len(dst) == len(old(dst)) && i+len(src) <= len(dst)
func store(i int, dst, src []byte) { fill(dst, src, i) }

//lean:requires 0 <= i && i <= 1000 && len(src) <= 1000
//lean:on_panic i+len(src) > len(dst)
//lean:ensures len(dst) == len(old(dst)) && i+len(src) <= len(dst)
func fill(dst, src []byte, i int) { copy(dst[i:i+len(src)], src) }

// Read has the statement for a parameter that it only reads.
//
//lean:requires 0 <= i && i <= 1000
//lean:ensures bad == (i > len(s)) && (!bad ==> n == i)
func Read(s []int, i int) (n int, bad bool) {
	defer recoverBlock(&bad)
	s = s[:len(s):len(s)]
	n = len(s[:i])
	return n, false
}

// Part has room behind part: the bound of part can be more than its length.
//
//lean:requires 0 <= i && i <= 1 && len(s) > 0
//lean:ensures !bad ==> n == i
func Part(s []int, i int) (n int, bad bool) {
	defer recoverBlock(&bad)
	s = s[:len(s):len(s)]
	part := s[:1]
	n = len(part[:i])
	return n, false
}

// Early uses the parameter before the statement.
//
//lean:requires 0 <= i && i <= len(s)
//lean:ensures !bad ==> n == i
func Early(s []int, i int) (n int, bad bool) {
	defer recoverBlock(&bad)
	n = len(s[:i])
	s = s[:len(s):len(s)]
	return n + len(s) - len(s), false
}

// Again gives the parameter another slice after the statement.
//
//lean:requires 0 <= i && i <= 1 && len(s) > 0
//lean:ensures !bad ==> n == i
func Again(s []int, i int) (n int, bad bool) {
	defer recoverBlock(&bad)
	s = s[:len(s):len(s)]
	s = s[:1]
	n = len(s[:i])
	return n, false
}

// some gets a slice with room from Room.
//
//lean:requires 0 <= i && i <= len(s)
//lean:ensures result == i
func some(s []int, i int) int { return len(s[:i]) }

// Room and NoRoom call some.
//
//lean:requires len(s) > 2
//lean:ensures result == 1
func Room(s []int) int { return some(s[:2], 1) }

//lean:requires len(s) > 2
//lean:ensures result == 2
func NoRoom(s []int) int {
	s = s[:len(s):len(s)]
	return some(s, 2)
}
