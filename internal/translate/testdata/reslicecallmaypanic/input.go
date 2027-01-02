package reslicecallmaypanic

import (
	"fmt"
	"io"
	"sort"
)

// Issue #407: Take is fine without //lean:may_panic (its proof shows that
// n <= len(s), and then Go does not panic either). In a //lean:may_panic
// function, a direct call of it needs a proof of n <= len(s) too. The model
// can lose the error of a function value and of a method that the standard
// library calls, so the translator rejects these.

//lean:requires 0 <= n && n <= len(s)
//lean:ensures result == n
func Take(s []int, n int) int {
	t := s[:n]
	return len(t)
}

//lean:may_panic
//lean:ensures result == 99
func Caller() int {
	s := make([]int, 1, 4)
	return Take(s, 3)
}

// A chain of calls, and a function that is not called by name.

func Mid(s []int, n int) int { return Take(s, n) }

//lean:may_panic
func Chain(s []int) int { return Mid(s, 3) }

// A method called through an interface, and a function variable.

type I interface{ Cut(n int) int }

type T struct{ s []int }

func (t T) Cut(n int) int { return len(t.s[:n]) }

//lean:may_panic
func ViaInterface(i I) int { return i.Cut(3) }

var cutter = func(s []int, n int) int { return len(s[:n]) }

//lean:may_panic
func ViaVar(s []int) int { return cutter(s, 3) }

// A method that sort.Sort calls.

type byLen [][]int

func (b byLen) Len() int           { return len(b) }
func (b byLen) Swap(i, j int)      { b[i], b[j] = b[j], b[i] }
func (b byLen) Less(i, j int) bool { return len(b[i][:2]) < len(b[j][:2]) }

// A function literal, and a function as a value.

//lean:may_panic
func Literal(s []int, n int) int {
	f := func() int { return len(s[:n]) }
	return f()
}

//lean:may_panic
func Value(s []int, n int) int {
	f := Take
	return f(s, n)
}

func UsesLiteral(s []int, n int) int {
	f := func() int { return Take(s, n) }
	return f()
}

//lean:may_panic
func ViaUsesLiteral(s []int, n int) int { return UsesLiteral(s, n) }

// A direct call of a method.
//
//lean:may_panic
func Direct(t T, n int) int { return t.Cut(n) }

//lean:may_panic
func Sorted(x [][]int) { sort.Sort(byLen(x)) }

// Not rejected: no //lean:may_panic, so each proof shows that the model does
// not panic, and then Go does not.

//lean:requires 0 <= n && n <= len(s)
func NoPanic(s []int, n int) int { return Take(s, n) }

// Not rejected: the callee uses len(s), 0 or no upper bound.

func Whole(s []int) int { return len(s[1:len(s)]) + len(s[:0]) + len(s[0:]) }

//lean:may_panic
//lean:ensures result >= 0
func Fine(s []int) int {
	if len(s) == 0 {
		return 0
	}
	return Whole(s)
}

// Not a may_panic function, but it reaches Less through sort.Sort, so a
// //lean:may_panic function that calls it is rejected.

func SortAll(x [][]int) { sort.Sort(byLen(x)) }

//lean:may_panic
func ViaSortAll(x [][]int) { SortAll(x) }

// named has its method from an interface of the standard library.
type named interface{ fmt.Stringer }

type part struct{ n int }

//lean:requires 0 <= p.n && p.n <= 1
func (p part) String() string {
	s := make([]byte, 1, 4)
	return string(s[:p.n])
}

func newNamed() named { return part{3} }

// Go returns 3.
//
//lean:may_panic
//lean:ensures result == 99
func CallsStringer() int { return len(newNamed().String()) }

// Write does not run in CallsWriter: the model of an io.Writer has no type of
// the program.
//
//lean:requires 0 <= p.n && p.n <= len(b)
func (p part) Write(b []byte) (int, error) { return len(b[:p.n]), nil }

//lean:may_panic
func CallsWriter(w io.Writer, b []byte) int {
	n, _ := w.Write(b)
	return n
}
