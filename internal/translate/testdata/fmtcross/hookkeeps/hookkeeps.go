// Package hookkeeps gives package depwrite an UnmarshalJSON that keeps its argument, which the
// library finds with a type assertion (issue #911).
package hookkeeps

import "example.com/fmtcross/depwrite"

type box struct{ b []byte }

type raw struct{ b []byte }

func (r *raw) UnmarshalJSON(b []byte) error { r.b = b; return nil }

//lean:trusted
func Keep(q *box, b []byte) {
	r := &raw{}
	depwrite.Decode(b, r)
	q.b = r.b
}
