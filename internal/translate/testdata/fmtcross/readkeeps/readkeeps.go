// Package readkeeps gives package depwrite a Read that keeps its argument (issue #911).
package readkeeps

import "example.com/fmtcross/depwrite"

type box struct{ b []byte }

type source struct{ b []byte }

func (s *source) Read(b []byte) (int, error) { s.b = b; return 0, nil }

//lean:trusted
func KeepRead(q *box, b []byte) {
	s := &source{}
	depwrite.Fill(s, b)
	q.b = s.b
}

//lean:trusted
func KeepFull(q *box, b []byte) {
	s := &source{}
	depwrite.Full(s, b)
	q.b = s.b
}
