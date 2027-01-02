package fmtpureerrverb

import "fmt"

// An Error method that prints an error field by its text is pure, as the calls
// go down the error. With another verb, fmt prints the fields of the error in
// the field, and calls the Format or the GoString of a value in them (issue
// #1836). Here that Format does not end, so each print is rejected.
type Z int

func (z Z) Format(s fmt.State, r rune) {
	for z == 1 {
	}
}

// X is an error that has a Z in a field. Its own text does not need it.
type X struct{ F Z }

func (X) Error() string { return "x" }

// Each type below is in an interface of its own, so that the model leaves out
// its Error method, and says nothing about it.
type D struct{ err error }

func (e D) Error() string { return fmt.Sprintf("%d", e.err) }
func (e D) Dec()          {}

type IDec interface{ Dec() }

//lean:ensures true
func PrintDec(x IDec) { fmt.Println(x) }

type S struct{ err error }

func (e S) Error() string { return fmt.Sprintf("%#v", e.err) }
func (e S) Sharp()        {}

type ISharp interface{ Sharp() }

//lean:ensures true
func PrintSharp(x ISharp) { fmt.Println(x) }

// The second argument has no verb: fmt prints it with its type.
type M struct{ err error }

func (e M) Error() string { return fmt.Sprintf("%v", e.err, e.err) }
func (e M) More()         {}

type IMore interface{ More() }

//lean:ensures true
func PrintMore(x IMore) { fmt.Println(x) }

type F struct {
	format string
	err    error
}

func (e F) Error() string { return fmt.Sprintf(e.format, e.err) }
func (e F) Any()          {}

type IAny interface{ Any() }

//lean:ensures true
func PrintAny(x IAny) { fmt.Println(x) }
