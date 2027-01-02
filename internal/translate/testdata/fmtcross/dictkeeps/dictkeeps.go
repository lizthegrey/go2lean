// Package dictkeeps gives package depwrite a Reset that keeps its second argument. Its name is
// known because package depwrite calls it on an interface of the library (issue #911).
package dictkeeps

import (
	"io"

	"example.com/fmtcross/depwrite"
)

type box struct{ b []byte }

type dict struct{ b []byte }

func (d *dict) Reset(_ io.Reader, b []byte) error { d.b = b; return nil }

//lean:trusted
func Keep(q *box, b []byte) {
	d := &dict{}
	depwrite.Dict(d, b)
	q.b = d.b
}
