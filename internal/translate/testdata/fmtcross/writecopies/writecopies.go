// Package writecopies gives package depwrite a Write that copies its argument, and a Read that
// writes it (issue #911). The functions are accepted, and only Fill changes its argument.
package writecopies

import "example.com/fmtcross/depwrite"

type sink struct {
	b  []byte
	xs []int
}

func (s *sink) Write(b []byte) (int, error) { s.b = append(s.b, b...); return len(b), nil }

type zeros struct{}

func (zeros) Read(b []byte) (int, error) {
	for i := range b {
		b[i] = 0
	}
	return len(b), nil
}

//lean:trusted
func Size(b []byte) int {
	s := &sink{}
	depwrite.Copy(s, b)
	return len(s.b)
}

//lean:trusted
func Fill(b []byte) { depwrite.Fill(zeros{}, b) }

// hold keeps its argument, and the library does not call it.
func (s *sink) hold(b []byte) { s.b = b }

// Push keeps memory of another type.
func (s *sink) Push(xs []int) { s.xs = xs }
