// Package panicmemoryreject panics with the memory of a package-level variable. A
// //lean:trusted function can recover the value and write it, and the model has the
// variable as a constant (issue #1363).
package panicmemoryreject

import (
	"bytes"
	"net"
)

var t = []byte{0}

type box struct{ b []byte }

type bufError struct{ b []byte }

func (e bufError) Error() string { return "buf" }

//lean:may_panic
func direct() { panic(t) }

//lean:may_panic
func local() { u := t[:1]; panic(u) }

//lean:may_panic
func inStruct() { panic(box{t}) }

//lean:may_panic
func inError() { panic(bufError{t}) }

// bang is right: its callers decide.
//
//lean:may_panic
func bang(b []byte) { panic(b) }

//lean:may_panic
func param() { bang(t) }

//lean:may_panic
func generic[V any](v V) { panic(v) }

//lean:may_panic
func typeParam() { generic(t) }

//lean:may_panic
func literal() { f := func() { panic(t) }; f() }

//lean:may_panic
func library() { u := bytes.TrimSpace(t); panic(u) }

func maker() func([]byte) { return func(b []byte) { bang(b) } }

//lean:may_panic
func made() { g := maker(); g(t) }

// address gives the library an address with t: the error has it.
//
//lean:may_panic
func address() {
	if _, err := net.DialUDP("nope", nil, &net.UDPAddr{IP: t}); err != nil {
		panic(err)
	}
}

//lean:trusted
func set() {
	defer func() { recover().([]byte)[0] = 7 }()
	direct()
}

// F gives 7 in Go.
//
//lean:ensures r == 0
func F() (r byte) { set(); return t[0] }

// All calls the others.
//
//lean:may_panic
//lean:ensures true
func All() {
	local()
	inStruct()
	inError()
	param()
	typeParam()
	literal()
	made()
	library()
}
