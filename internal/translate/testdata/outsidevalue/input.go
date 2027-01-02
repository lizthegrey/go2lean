// Package outsidevalue has values of the program that can hold a value of a caller: an interface
// of the program with a type that has an error in it, and function values (issue #1161). The state
// is unknown after a call of them. The functions with a name that starts with Ok keep it.
package outsidevalue

import "errors"

var count int

func Reset() { count = 0 }

type texter interface{ Text() string }

type box struct{ e error }

func (b box) Text() string {
	if b.e == nil {
		return ""
	}
	return b.e.Error()
}

type plain struct{ n int }

func (plain) Text() string { return "p" }

type namer interface{ Name() string }

func (plain) Name() string { return "n" }

type gen[T any] struct{ v T }

func text(e error) string { return e.Error() }

func call(t texter) string { return t.Text() }

func apply(f func(error) string, e error) string { return f(e) }

func add(f func(int) int, n int) int { return f(n) }

func Local(e error) string { count = 1; var t texter = box{e}; return t.Text() }

func Param(t texter) string { count = 1; return t.Text() }

func Call(e error) string { count = 1; return call(box{e}) }

func Slice(ts []texter) (n int) {
	count = 1
	for _, t := range ts {
		n += len(t.Text())
	}
	return n
}

func Generic(e error) string { count = 1; b := gen[error]{e}; return b.v.Error() }

func Named(e error) string { count = 1; f := text; return f(e) }

func Method(e error) string { count = 1; b := box{e}; f := b.Text; return f() }

func Apply(e error) string { count = 1; return apply(text, e) }

func OkPlain() string { count = 1; var t texter = plain{1}; return t.Text() }

func OkNamer(n namer) string { count = 1; return n.Name() }

func OkNamed() string { count = 1; f := text; return f(errors.New("a")) }

func OkAdd(n int) int { count = 1; return add(func(x int) int { return x + 1 }, n) }

func (b *box) set(e error) { b.e = e }

func fill(p *error, e error) { *p = e }

func mk(e error) func() string { return func() string { return e.Error() } }

// Stored gives the error to a method that keeps it.
func Stored(e error) string { count = 1; var b box; b.set(e); return b.e.Error() }

// Filled gives the address of a variable to a function that puts the error there.
func Filled(e error) string { count = 1; var x error; fill(&x, e); return x.Error() }

// Made calls a function literal that another function gives.
func Made(e error) string { f := mk(e); count = 1; return f() }
