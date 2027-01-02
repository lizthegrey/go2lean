// Package crossinsideok is crossinside with a pure String, next to a package with
// an error that wraps an error: the String is no error. The Error prints an
// interface, which can hold an address, so the trusted function cannot give it (issue #1956).
package crossinsideok

import (
	"example.com/fmtcross/depinsidemap"
	"example.com/fmtcross/depseespure"
	"example.com/fmtcross/depwrapfmt"
)

//lean:trusted
func New() error {
	e, m := depinsidemap.Hidden()
	m[1] = depseespure.A{}
	return e
}

//lean:ensures true
func Run() {
	_ = depwrapfmt.Num()
	depseespure.ShowErr(New())
}
