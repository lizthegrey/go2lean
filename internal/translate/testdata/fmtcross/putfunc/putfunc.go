// Package putfunc gives a function that makes the value, whose type is not in the arguments of
// the call (issue #911).
package putfunc

import (
	"example.com/fmtcross/depboth"
	"example.com/fmtcross/depsink"
)

type box struct{ b []byte }

//lean:trusted
func Keep(q *box, b []byte) {
	s := depsink.New()
	depboth.From(func() depboth.Putter { return s }, b)
	q.b = s.Kept()
}
