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
