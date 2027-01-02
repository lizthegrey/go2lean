// Package errstaticok is errstatic with a pure String, and a value whose pointer has the
// String with an effect, which fmt does not call. The program is right, and it is an error:
// E.Error can call the Error of depinsideptr, which prints a value of any type, and go2lean
// does not see that no value there is a *depstatic.P (issue #1713).
package errstaticok

import (
	"fmt"

	"example.com/fmtcross/depinsideptr"
	"example.com/fmtcross/depstatic"
	"example.com/fmtcross/depstaticpure"
)

type H struct {
	F depstaticpure.A
	G depstatic.P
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
