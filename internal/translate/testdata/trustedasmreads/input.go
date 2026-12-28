// Package trustedasmreads has functions in assembly that only read some of
// their arguments (//lean:reads).
package trustedasmreads

import "errors"

var errShort = errors.New("short")

// next writes dst.
//
//lean:trusted
//lean:reads src
//lean:requires 0 <= i && i <= len(src)
//lean:ensures 0 <= n && len(dst) == len(old(dst))
//go:noescape
func next(src, dst []byte, i int) (n int)

// sum reads the memory of all its pointers.
//
//lean:trusted
//lean:slice src
//lean:reads src, table
//lean:requires 0 < len(src) && table != nil && n == len(src)
//lean:ensures 0 <= s
//go:noescape
func sum(src *byte, table *[4]uint16, n int) (s int)

//lean:requires e != nil
//lean:ensures e != nil && (*e == nil) == (old(*e) == nil && !panicking())
func recoverBlock(e *error) {
	if r := recover(); r != nil && *e == nil {
		*e = errShort
	}
}

// encode writes only dst, because next does.
//
//lean:on_panic true
//lean:ensures len(dst) == len(old(dst))
func encode(src, dst []byte) int {
	n := next(src, dst, 0)
	dst[n] = 1
	return n
}

// Encode knows all of src after a panic too, and only the length of dst.
//
//lean:ensures forall i int :: 0 <= i && i < len(src) ==> src[i] == old(src)[i]
//lean:ensures len(dst) == len(old(dst))
func Encode(src, dst []byte) (size int, err error) {
	defer recoverBlock(&err)
	return encode(src, dst), nil
}

type state struct {
	table [4]uint16
	n     int
}

// Sum keeps the table.
//
//lean:requires s != nil && 0 < len(src)
//lean:ensures s != nil && s.n == result && s.table[1] == old(s.table[1])
func (s *state) Sum(src []byte) int {
	n := sum(&src[0], &s.table, len(src))
	s.n = n
	return n
}

// Any can panic. A call of next that its contract does not permit could write
// src, so the contract of Any excludes one (GoError.mayPanic).
//
//lean:may_panic
//lean:requires 0 <= i && i <= len(src)
//lean:ensures forall i int :: 0 <= i && i < len(src) ==> src[i] == old(src)[i]
func Any(src, dst []byte, i int) int { return next(src, dst, i) }

var primes = [4]uint8{2, 3, 5, 7}

// Prime gives a package-level variable to assembly that only reads it.
//
//lean:requires len(dst) > 0
//lean:ensures result == 5
func Prime(dst []byte) uint8 {
	next(primes[:], dst, 1)
	return primes[2]
}

// rest reads its ... parameter.
//
//lean:trusted
//lean:reads xs
//lean:requires n == len(xs)
//go:noescape
func rest(n int, xs ...byte)

//lean:requires 0 < len(xs)
//lean:ensures xs[0] == old(xs)[0]
func Rest(xs []byte) { rest(len(xs), xs...) }
