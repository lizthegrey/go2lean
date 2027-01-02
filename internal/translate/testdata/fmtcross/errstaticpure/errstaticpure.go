// Package errstaticpure is errstatic with a pure String, which is no error. The Error prints an
// interface, which can hold an address, so the trusted function cannot give it (issue #1956).
package errstaticpure

import (
	"fmt"

	"example.com/fmtcross/depinsideptr"
	"example.com/fmtcross/depstaticpure"
)

type H struct {
	F depstaticpure.A
}

func (H) Foo() int { return 1 }

//lean:trusted
func New() error {
	e, m := depinsideptr.Hidden()
	m[0] = H{}
	return e
}

type E struct{ err error }

func (e E) Error() string {
	if e.err == nil {
		return ""
	}
	return e.err.Error()
}

//lean:ensures true
func Run() { fmt.Println(E{New()}) }
