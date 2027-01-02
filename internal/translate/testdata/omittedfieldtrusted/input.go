// Package omittedfieldtrusted has //lean:trusted functions that get or give a struct with an
// omitted field. The model has such a function only as a function of its arguments, so it
// would give the same result for two values that Go tells apart (issue #1789).
package omittedfieldtrusted

import "io"

type S struct {
	N int
	w io.Writer
}

//lean:trusted
func Trusted(s S) int { return 1 }

//lean:trusted
func TrustedPointer(s *S) {}

//lean:trusted
func TrustedResult() []S { return nil }

//lean:trusted
func (s S) TrustedMethod() int { return s.N }

//lean:trusted
func TrustedFunc(f func(S) int) int { return 1 }

type Shape interface{ Area() int }

type Holds struct{ V S }

func (h Holds) Area() int { return h.V.N }

//lean:trusted
func TrustedShape(a Shape) int { return 1 }

// Number gets no such value.
//
//lean:trusted
//lean:ensures result == n
func Number(n int) int { return n }

//lean:ensures result == s.N
func Use(s S) int { return Number(s.N) }
