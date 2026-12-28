// Package recoveredio reads inputs and calls assembly in functions that recover.
package recoveredio

import (
	"errors"
	"time"
)

var ErrShort = errors.New("short")

//lean:requires e != nil
//lean:ensures e != nil
//lean:ensures old(*e) == nil && panicking() ==> errors.Is(*e, ErrShort)
//lean:ensures (*e == nil) == (old(*e) == nil && !panicking())
func rec(e *error) {
	if r := recover(); r != nil && *e == nil {
		*e = ErrShort
	}
}

// roll gives a number that go2lean does not know.
//
//lean:trusted
//lean:requires n <= len(dst)
//lean:ensures len(dst) == len(old(dst)) && 0 <= result
func roll(dst []byte, n int) int {
	r := time.Now().Second()
	for i := 0; i < n; i++ {
		dst[i] = byte(r)
	}
	return r
}

//lean:on_panic true
//lean:requires n <= len(dst)
//lean:ensures len(dst) == len(old(dst)) && 0 <= result && result < len(dst)
func At(dst []byte, n int) int {
	r := roll(dst, n)
	dst[r] = 1
	return r
}

//lean:requires n <= len(dst)
//lean:ensures len(dst) == len(old(dst))
//lean:ensures err == nil ==> 0 <= k && k < len(dst)
//lean:ensures err != nil ==> k == 0
func Roll(dst []byte, n int) (k int, err error) {
	defer rec(&err)
	r := At(dst, n)
	return r, nil
}

// Seconds reads an input before it can panic.
//
//lean:ensures len(xs) == 0 ==> result == 0
func Seconds(xs []int) int {
	defer quiet()
	d := time.Now().Second()
	return d - d + xs[0]
}

func quiet() { recover() }

// delay has a method String too, and it is not a value of a namer.
const delay time.Duration = 1

type namer interface{ String() string }

type word struct{ k int }

func (word) String() string { return "abc" }

func newNamer() namer { return word{1} }

func nameLen() int {
	v := newNamer()
	return len(v.String())
}

func ignore() { _ = recover() }

//lean:ensures r == 3 || r == 0
func NameLen() (r int) {
	defer ignore()
	return nameLen()
}

type match struct{ off, n int }

type table struct {
	hash [16]uint32
	n    int
}

// next finds matches, and writes them to seqs.
//
//lean:trusted
//lean:requires t != nil && 0 <= si && si <= len(src)
//lean:ensures t != nil && len(seqs) == len(old(seqs)) && len(src) == len(old(src))
//lean:ensures 0 <= n && n <= len(seqs) && si < end && end <= len(src) + 1
//go:noescape
func next(t *table, src []byte, seqs []match, si int) (n, end int)

// put writes n bytes.
//
//lean:requires 0 <= di
//lean:on_panic len(dst) <= di
//lean:ensures len(dst) == len(old(dst)) && result == di + 1 && di < len(dst)
func put(dst []byte, di int, seqs ...match) int {
	dst[di] = byte(len(seqs))
	return di + 1
}

// Compress has the shape of lz4's compressBlockHC.
//
//lean:requires len(dst) < 1<<40 && len(src) < 1<<40
//lean:ensures len(dst) == len(old(dst))
//lean:ensures err == nil ==> 0 <= n && n <= len(dst)
//lean:ensures err != nil ==> n == 0
func Compress(dst, src []byte) (n int, err error) {
	defer rec(&err)
	var t table
	var seqs [4]match
	di, si := 0, 0
	//lean:invariant 0 <= si && si <= len(src) + 1 && 0 <= di && di <= len(dst) && len(dst) == len(old(dst)) && len(seqs) == 4
	//lean:decreases len(src) + 1 - si
	for si < len(src) {
		var k int
		k, si = next(&t, src, seqs[:], si)
		if k == 0 {
			return di, nil
		}
		di = put(dst, di, seqs[:k]...)
	}
	return di, nil
}
