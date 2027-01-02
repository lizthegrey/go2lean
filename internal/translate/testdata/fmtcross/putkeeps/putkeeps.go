// Package putkeeps gives a value of package depsink to a function of package depput, whose
// interface it has (issue #911). This package sees the Put that keeps its argument only there.
package putkeeps

import (
	"example.com/fmtcross/depput"
	"example.com/fmtcross/depsink"
)

type box struct{ b []byte }

//lean:trusted
func Keep(q *box, b []byte) {
	s := depsink.New()
	depput.Give(s, b)
	q.b = s.Kept()
}
