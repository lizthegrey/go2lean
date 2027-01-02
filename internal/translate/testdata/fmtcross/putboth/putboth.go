// Package putboth calls a function that gives a slice to a value that is safe, and to one that keeps it
// (issue #911).
package putboth

import (
	"example.com/fmtcross/depboth"
	"example.com/fmtcross/depsink"
)

type box struct{ b []byte }

//lean:trusted
func Keep(q *box, b []byte) {
	s := depsink.New()
	depboth.Log = s
	depboth.Both(depsink.Skip{}, b)
	q.b = s.Kept()
}
