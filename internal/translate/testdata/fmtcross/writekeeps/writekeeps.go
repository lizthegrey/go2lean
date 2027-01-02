// Package writekeeps gives package depwrite a Write that keeps its argument, which the
// documentation of io.Writer forbids (issue #911).
package writekeeps

import "example.com/fmtcross/depwrite"

type box struct{ b []byte }

type sink struct{ b []byte }

func (s *sink) Write(b []byte) (int, error) { s.b = b; return len(b), nil }

//lean:trusted
func Keep(q *box, b []byte) {
	s := &sink{}
	depwrite.Copy(s, b)
	q.b = s.b
}
