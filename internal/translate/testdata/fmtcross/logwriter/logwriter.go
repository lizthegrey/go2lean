// Package logwriter has writers that write their argument (issue #1422).
package logwriter

// W writes its argument.
type W struct{}

func (W) Write(b []byte) (int, error) { b[0] = 7; return 1, nil }

type hidden struct{}

func (hidden) Write(b []byte) (int, error) { b[0] = 7; return 1, nil }

// New gives a writer whose type no other package can name.
func New() any { return hidden{} }
