// Package typeuse has parameters and results with instances of generic structs of another
// package, and with a type of a package that it does not import itself (issue #146).
package typeuse

import (
	"example.com/multipkg/typebox"
	"example.com/multipkg/typemid"
)

type Q struct{ A int8 }

type S struct {
	B typebox.Box[Q]
	C []typebox.Box[string]
}

func Int(b typebox.Box[int]) typebox.Box[int] { return typebox.Mk(b.V + 1) }

func Nested(b typebox.Box[typebox.Box[Q]]) typebox.Box[typebox.Box[Q]] { return b }

func Two(a typebox.Box[int64], b typebox.Box[string]) (typebox.Box[int64], typebox.Box[string]) {
	return a, b
}

func Pair(p typebox.Pair[string, []typebox.Box[Q]]) typebox.Pair[string, []typebox.Box[Q]] {
	return p
}

func Field(s S) S { s.B.V.A++; return s }

func Map(m map[string]typebox.Box[int]) map[string]typebox.Box[int] { return m }

func Mid(m typemid.M) typemid.M { m.P.X++; return m }

func Slice(ms []typemid.M) []typemid.M { return ms }

func Get(n int) typemid.M { return typemid.Get(n) }
