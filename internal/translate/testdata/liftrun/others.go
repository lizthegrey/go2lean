package p

import (
	"iter"
	"math/bits"
	str "strings"

	strconv "math"
)

// Functions in another file than the programs that call them.

func otherBits(s []int, f func(x int)) {
	for _, x := range s {
		f(bits.Len(uint(x & 255)))
	}
}
func otherText(n int, f func(s string) bool) bool {
	for _, t := range str.Split("a,bb,ccc,dddd", ",") {
		if n--; n < 0 || !f(str.ToUpper(t)) {
			return false
		}
	}
	return true
}

// strconv is another package in programs.go.
func otherName(f func(x int)) { f(int(strconv.Abs(-3))) }

func otherCount(n int) iter.Seq2[int, string] {
	return func(yield func(int, string) bool) {
		for i := 0; i < bits.Len(uint(n&31)); i++ {
			if !yield(i, str.Repeat("x", i)) {
				return
			}
		}
	}
}
func (l *liftList) otherWalk(f func(x int) bool) bool {
	if l == nil {
		return true
	}
	return f(l.sum) && l.next.otherWalk(f)
}

// otherBack gives its function to one of programs.go.
func otherBack(f func(int), x int) { liftTwice(f, bits.Len(uint(x&7))) }

func C133(a, b int, s []int) (int, []int) { // a program in this file, and functions in the other one
	n := 0
	liftTwice(func(x int) { n = n*2 + x }, a)
	for i, x := range (&liftList{xs: s}).Pairs() {
		if x == b {
			return i, s
		}
		n += x
	}
	return n, nil
}
