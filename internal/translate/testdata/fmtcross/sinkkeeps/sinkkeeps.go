// Package sinkkeeps gives a value of package depsink to package depwrite (issue #911). It sees the
// type of neither the Write nor the call of it.
package sinkkeeps

import (
	"example.com/fmtcross/depsink"
	"example.com/fmtcross/depwrite"
)

type box struct{ b []byte }

//lean:trusted
func Keep(q *box, b []byte) {
	s := depsink.New()
	depwrite.Copy(s, b)
	q.b = s.Kept()
}
