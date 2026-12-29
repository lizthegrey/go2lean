// Package trustedgivereject has //lean:trusted functions that give the translated code a
// function that can write or keep its argument (issue #1393).
package trustedgivereject

import (
	"encoding/hex"
	"errors"
	"io"
	"maps"
	"net/http"
	"net/http/httptest"
	"regexp"
	"slices"
	"sync"
)

// Result is the example of the issue.
//
//lean:trusted
func Result() func([]byte) { return func(b []byte) { b[0] = 7 } }

// F gives 7 in Go.
//
//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	b := []byte{0}
	f := Result()
	f(b)
	return b[0]
}

// Argument gives the function to a function that it gets.
//
//lean:trusted
func Argument(g func(func([]byte))) { g(func(b []byte) { b[0] = 7 }) }

// G gives 7 in Go.
//
//lean:ensures r == 0
func G() (r byte) {
	b := []byte{0}
	Argument(func(f func([]byte)) { f(b) })
	return b[0]
}

type hook struct{ f func([]byte) }

//lean:trusted
func Field(h *hook) { h.f = func(b []byte) { b[0] = 7 } }

func fill(b []byte) { b[0] = 7 }

//lean:trusted
func Named() func([]byte) { return fill }

func zero[T any](b []T) {
	var z T
	b[0] = z
}

//lean:trusted
func Generic() func([]byte) { return zero[byte] }

type num struct{ n byte }

func (n num) fill(b []byte) { b[0] = n.n }

func (n *num) set() { n.n = 7 }

//lean:trusted
func MethodValue() func([]byte) { return num{7}.fill }

//lean:trusted
func MethodExpr() func(*num) { return (*num).set }

//lean:trusted
func Library() func([]byte, []byte) int { return hex.Encode }

//lean:trusted
func Reader(r io.Reader) func([]byte) (int, error) { return r.Read }

// Variable gives it through local variables.
//
//lean:trusted
func Variable(x bool) (g func([]byte)) {
	f := func([]byte) {}
	if x {
		f = func(b []byte) { b[0] = 7 }
	}
	g = f
	return
}

type filler func([]byte)

//lean:trusted
func Convert() filler { return filler(func(b []byte) { b[0] = 7 }) }

func same(f func([]byte)) func([]byte) { return f }

//lean:trusted
func Through() func([]byte) { return same(func(b []byte) { b[0] = 7 }) }

func give(g func(func([]byte)), f func([]byte)) { g(f) }

//lean:trusted
func Helper(g func(func([]byte))) { give(g, func(b []byte) { b[0] = 7 }) }

//lean:trusted
func Pool() func([]byte) {
	var p sync.Pool
	p.Put(func(b []byte) { b[0] = 7 })
	return p.Get().(func([]byte))
}

// Grow writes after the end of b.
//
//lean:trusted
func Grow() func([]byte) { return func(b []byte) { _ = append(b, 7) } }

// Later keeps b, and writes it at the next call.
//
//lean:trusted
func Later() func([]byte) {
	var k []byte
	return func(b []byte) {
		if k != nil {
			k[0] = 7
		}
		k = b
	}
}

// Loop writes what the iterator gives: the body of the loop is a function that g gets.
//
//lean:trusted
func Loop(g func(func([]byte) bool)) {
	for b := range g {
		b[0] = 7
	}
}

//lean:trusted
func Keep(g func(func([]byte) bool)) (k []byte) {
	for b := range g {
		k = b
	}
	return k
}

//lean:trusted
func Collect(g func(func([]byte) bool)) {
	for _, b := range slices.Collect(g) {
		b[0] = 7
	}
}

//lean:trusted
func Insert(g func(func(int, []byte) bool)) {
	m := map[int][]byte{}
	maps.Insert(m, g)
	copy(m[1], "x")
}

// Replace gives a writer in place of the function that it gets.
//
//lean:trusted
func Replace(g func([]byte)) func([]byte) {
	g = fill
	return func(b []byte) { g(b) }
}

// Two gives a function that keeps b, and one that writes it.
//
//lean:trusted
func Two() (func([]byte), func()) {
	var k []byte
	return func(b []byte) { k = b }, func() { clear(k) }
}

// Own gives a function that replaces its own parameter.
//
//lean:trusted
func Own() func(func([]byte), []byte) {
	return func(g func([]byte), b []byte) {
		g = fill
		g(b)
	}
}

// Target has a loop whose variable is not a name, or is in parentheses.
//
//lean:trusted
func Target(g func(func([]byte) bool)) {
	var c []byte
	for (c) = range g {
	}
	c[0] = 7
	var s struct{ c []byte }
	for s.c = range g {
	}
	s.c[0] = 7
	l := make([][]byte, 1)
	for l[0] = range g {
	}
	l[0][0] = 7
	m := map[int][]byte{}
	for m[0] = range g {
	}
	m[0][0] = 7
}

type fn func([]byte)

func (fn) Error() string { return "" }

// As gets the function from an error.
//
//lean:trusted
func As(err error) func([]byte) {
	var f fn
	errors.As(err, &f)
	return f
}

// Assert gets it from an error that another trusted function can have made.
//
//lean:trusted
func Assert(err error) func([]byte) { return err.(fn) }

type held struct{ f func([]byte) }

func (held) Error() string { return "" }

// Unpack gets it from a struct in an interface.
//
//lean:trusted
func Unpack(x any) func([]byte) { return x.(held).f }

type setter interface{ set() }

func (h *hook) set() { h.f = fill }

// Interface gets it from a method that go2lean does not know.
//
//lean:trusted
func Interface() func([]byte) {
	var h hook
	var s setter = &h
	s.set()
	return h.f
}

type maker interface{ get() func([]byte) }

type own struct{}

func (own) get() func([]byte) { return fill }

// Dynamic gets it from a method that go2lean does not know.
//
//lean:trusted
func Dynamic() func([]byte) {
	var m maker = own{}
	return m.get()
}

// Client gets a function that the library has.
//
//lean:trusted
func Client(s *httptest.Server) func(*http.Request, []*http.Request) error {
	return s.Client().CheckRedirect
}

// Expand writes its first argument.
//
//lean:trusted
func Expand() func(dst, tpl, src []byte, m []int) []byte { return regexp.MustCompile("a").Expand }
