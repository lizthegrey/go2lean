// Package panicmemoryreject panics with the memory of a package-level variable. A
// //lean:trusted function can recover the value and write it, and the model has the
// variable as a constant (issue #1363).
package panicmemoryreject

import (
	"bytes"
	"errors"
	"fmt"
	"io"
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

func fill(b []byte) error { return bufError{b} }

// The error of a function of the program, of a writer that the caller gives, and of a
// function of the library that gets an error, can have t.
//
//lean:may_panic
func ownError() {
	if err := fill(t); err != nil {
		panic(err)
	}
}

//lean:may_panic
func writerError(w io.Writer) {
	if _, err := w.Write(t); err != nil {
		panic(err)
	}
}

//lean:may_panic
func wrapped() {
	err := fmt.Errorf("wrapped: %w", bufError{t})
	panic(err)
}

//lean:may_panic
func wrappedAny() {
	var a any = bufError{t}
	err := fmt.Errorf("wrapped: %w", a)
	panic(err)
}

//lean:may_panic
func joined() {
	err := errors.Join(bufError{t}, nil)
	panic(err)
}

type table struct{ get func() []byte }

type funcError struct{ get func() []byte }

func (e funcError) Error() string { return "func" }

func (b box) get() []byte { return b.b }

// The code that recovers a function can call it, and write what it gives.
//
//lean:may_panic
func function() { panic(func() []byte { return t }) }

//lean:may_panic
func functionInStruct() { panic(table{func() []byte { return t }}) }

//lean:may_panic
func functionInMap() { panic(map[string]func() []byte{"t": func() []byte { return t }}) }

//lean:may_panic
func functionInError() { panic(funcError{func() []byte { return t }}) }

//lean:may_panic
func functionLocal() { panic(func() []byte { u := t; return u }) }

//lean:may_panic
func functionMethod() { panic(box{t}.get) }

//lean:may_panic
func functionTakes() { panic(func(f func([]byte)) { f(t) }) }

//lean:may_panic
func functionVariable() { f := func(k func([]byte)) { k(t) }; panic(f) }

//lean:may_panic
func bangFunc(f func(func([]byte))) { panic(f) }

//lean:may_panic
func functionParam() { bangFunc(func(f func([]byte)) { f(t) }) }

//lean:may_panic
func functionTypeParam() { generic(func(f func([]byte)) { f(t) }) }

//lean:may_panic
func functionInAny() { panic([]any{table{func() []byte { return t }}}) }

//lean:may_panic
func functionConverted() { panic(error(funcError{func() []byte { return t }})) }

//lean:may_panic
func variable() { f := bang; f(t) }

func apply(f func([]byte), b []byte) { f(b) }

//lean:may_panic
func applied() { apply(bang, t) }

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
func All(w io.Writer) {
	local()
	inStruct()
	inError()
	param()
	typeParam()
	literal()
	made()
	library()
	ownError()
	writerError(w)
	wrapped()
	wrappedAny()
	joined()
	function()
	functionInStruct()
	functionInMap()
	functionInError()
	functionLocal()
	functionMethod()
	functionTakes()
	functionVariable()
	functionParam()
	functionTypeParam()
	functionInAny()
	functionConverted()
	variable()
	applied()
}
