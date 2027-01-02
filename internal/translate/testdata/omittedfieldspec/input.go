// Package omittedfieldspec has contracts that say something about an omitted field, or that a
// value with one is equal to another (issue #1789). Go can make each of them false.
package omittedfieldspec

import "io"

type S struct {
	N int
	w io.Writer
}

//lean:ensures result == s
func Equal(s S) (result S) { return S{N: s.N} }

//lean:ensures xs == old(xs)
func Slices(xs []S) { xs[0] = S{N: xs[0].N} }

//lean:ensures result.w == nil
func Field(s S) (result S) { return s }

//lean:def s = t
func same(s, t S) bool { return true }

//lean:ensures same(s, result)
func Def(s S) (result S) { return S{N: s.N} }

//lean:ensures forall i int :: 0 <= i && i < len(xs) ==> xs[i] == old(xs[i])
func Forall(xs []S) {}

// These say nothing of it.
//
//lean:requires len(xs) > 0 && xs[0].N > 0
//lean:ensures result.N == old(xs[0].N)
func Good(xs []S) (result S) { return xs[0] }
