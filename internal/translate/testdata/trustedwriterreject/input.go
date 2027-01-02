// Package trustedwriterreject has an io.Writer whose Write writes its argument, and
// //lean:trusted functions that can give it to the translated code (issue #1396).
package trustedwriterreject

import (
	"io"
	"log"
)

type S struct{ n int }

func (s S) Write(b []byte) (int, error) {
	b[0] = 7
	return 0, nil
}

//lean:trusted
func Result() io.Writer { return S{1} }

// F gives 7 in Go.
//
//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	b := []byte{0}
	w := Result()
	_, _ = w.Write(b)
	return b[0]
}

//lean:trusted
func Argument(f func(io.Writer)) { f(S{1}) }

//lean:trusted
func Logger() *log.Logger { return log.New(S{1}, "", 0) }

//lean:trusted
func Set(l *log.Logger) { l.SetOutput(S{1}) }

// G gives 7 in Go.
//
//lean:may_panic
//lean:ensures r == 0
func G() (r byte) {
	b := []byte{0}
	_, _ = log.Writer().Write(b)
	return b[0]
}

//lean:may_panic
//lean:ensures r == 0
func H(l *log.Logger) (r byte) {
	b := []byte{0}
	_, _ = l.Writer().Write(b)
	return b[0]
}
