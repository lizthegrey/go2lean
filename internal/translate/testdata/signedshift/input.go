// Package signedshift shifts by a count of a signed type, which panics if the
// count is negative.
package signedshift

//lean:requires 0 <= n
func Left(x uint64, n int) uint64 { return x << n }

//lean:requires 0 <= n
func Right(x int8, n int8) int8 {
	x >>= n
	return x
}

// Guarded shifts only if the count is not negative.
func Guarded(x uint32, n int) bool { return n >= 0 && x>>n == 1 }

// Order panics for the index before the count.
//
//lean:requires 0 <= i && i < len(a) && 0 <= n
func Order(a []uint16, i, n int) uint16 { return a[i] << n }

//lean:on_panic n < 0
func Panics(x uint64, n int) uint64 { return x >> n }

// Width gives the number of bits of x, or 32 (issue #1284). After the loop, its
// condition is false, which the last if reads.
//
//lean:ensures 0 <= result && result <= 32
func Width(x uint32) int {
	n := 0
	//lean:invariant 0 <= n && n <= 32
	//lean:decreases 32 - n
	for n < 32 && x>>n != 0 {
		n++
	}
	if n < 32 && x>>n != 0 {
		return -1
	}
	return n
}
