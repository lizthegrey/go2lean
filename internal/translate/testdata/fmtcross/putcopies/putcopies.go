// Package putcopies is putkeeps with a Put that copies its argument, which is accepted
// (issue #911).
package putcopies

import (
	"example.com/fmtcross/depput"
	"example.com/fmtcross/depsink"
)

type box struct{ b []byte }

//lean:trusted
func Keep(q *box, b []byte) {
	s := &depsink.Copies{}
	depput.Give(s, b)
	q.b = s.B
}
