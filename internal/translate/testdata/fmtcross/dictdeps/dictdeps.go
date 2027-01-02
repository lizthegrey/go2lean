// Package dictdeps is dictkeeps with a type of package depdict (issue #911).
package dictdeps

import (
	"example.com/fmtcross/depdict"
	"example.com/fmtcross/depwrite"
)

type box struct{ b []byte }

//lean:trusted
func Keep(q *box, b []byte) {
	d := &depdict.Dict{}
	depwrite.Dict(d, b)
	q.b = d.B
}
