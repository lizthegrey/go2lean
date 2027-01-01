// Package omits has a struct with a field that go2lean has no model for (issue #1789).
package omits

import "io"

type S struct {
	N   int
	Out io.Writer
}

//lean:ensures result.N == n
func Make(n int) S { return S{N: n} }

//lean:ensures true
func (s S) Twice() int { return 2 * s.N }

//lean:requires s != nil
//lean:ensures s.N == n
func (s *S) Set(n int) { s.N = n }

func (s S) Writes() bool { return s.Out != nil }

// Box is generic, and Holder has one of S: in h.B.Get, T is S, and no code there names it.
type Box[T any] struct{ V T }

func (b Box[T]) Get() T { return b.V }

type Holder struct {
	B Box[S]
	N int
}

// Kids contains itself, so no model has it, and the one of Kid has the other field.
type Kids []Kid

type Kid struct {
	Kids Kids
	N    int
}
