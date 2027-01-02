// Package typeskip has parameters that the Go test cannot write: the test skips them, and
// tests the others.
package typeskip

import "example.com/multipkg/typebox"

func Hidden(h typebox.Hidden) int { return h.B }

func Inner(i typebox.Inner) int { return i.K.A }

func MkHidden(n int) typebox.Hidden { return typebox.MkHidden(n) }

func MkInner(n int) typebox.Inner { return typebox.MkInner(n) }

type Q struct{ A int }

// The Lean side has no name for these type arguments.

func TagPtr(t typebox.Tag[*Q]) int { return t.N }

func TagFunc(t typebox.Tag[[]func() int]) int { return t.N }

// The Go test writes only the name of a type argument.

func TagHidden(t typebox.Tag[typebox.Hidden]) typebox.Tag[typebox.Hidden] { return t }

// W has a String method: the Go test prints a result without it, and writes no W.
type W struct {
	H typebox.Hidden
	N int
}

func (w W) String() string { return "w" }

func MkW(n int) W { return W{typebox.MkHidden(n), n} }
