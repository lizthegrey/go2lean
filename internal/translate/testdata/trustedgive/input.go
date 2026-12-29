// Package trustedgive has functions that a //lean:trusted function gives to the translated
// code, and that write no argument (issue #1393).
package trustedgive

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"io"
	"slices"
	"strings"
)

//lean:trusted
func size() func([]byte) int { return func(b []byte) int { return len(b) } }

// F reads its slice after the call.
//
//lean:may_panic
//lean:ensures r == 1
func F() (r byte) {
	b := []byte{1}
	f := size()
	_ = f(b)
	return b[0]
}

// clone gives a function that writes a copy.
//
//lean:trusted
func clone() func([]byte) []byte {
	return func(b []byte) []byte {
		c := append([]byte(nil), b...)
		if len(c) > 0 {
			c[0] = 7
		}
		return c
	}
}

func first(b []byte) byte { return b[0] }

//lean:trusted
func named() func([]byte) byte { return first }

//lean:trusted
func library() func([]byte) [32]byte { return sha256.Sum256 }

type num struct{ n int }

func (p *num) get() int { return p.n }

//lean:trusted
func method() func(*num) int { return (*num).get }

// number writes its parameter, which is a copy.
//
//lean:trusted
func number() func(int) int { return func(i int) int { i++; return i } }

// Uses calls them.
//
//lean:may_panic
//lean:ensures r == 1
func Uses() (r byte) {
	b := []byte{1}
	c := clone()
	_ = c(b)
	n := named()
	_ = n(b)
	h := library()
	_ = h(b)
	p := &num{1}
	m := method()
	_ = m(p)
	i := number()
	_ = i(p.n)
	return b[0]
}

func fill(b []byte) {
	if len(b) > 0 {
		b[0] = 7
	}
}

func zero[T any](b []T) {
	var z T
	if len(b) > 0 {
		b[0] = z
	}
}

func runs(f func([]byte)) { f(make([]byte, 1)) }

// inside only calls its writers, and gives them to functions that only call them.
//
//lean:trusted
func inside() func([]byte) int {
	b := []byte{2, 1}
	f := func(c []byte) { c[0] = 7 }
	f(b)
	f = fill
	if f != nil {
		f(b)
	}
	fill(b)
	zero[byte](b)
	runs(fill)
	runs(f)
	runs(func(c []byte) { c[0] = 7 })
	e := [][]byte{{1}}
	_ = slices.IndexFunc(e, func(c []byte) bool { c[0] = 7; return false })
	var last []byte
	for c := range slices.Values(e) {
		last = c
	}
	s := bufio.NewScanner(bytes.NewReader(b))
	s.Split(func(d []byte, end bool) (int, []byte, error) {
		clear(d)
		return len(d), nil, nil
	})
	for s.Scan() {
		last = s.Bytes()
	}
	n := len(b) + len(last) + len(slices.Collect(slices.Values(e)))
	return func(c []byte) int { return n + len(c) }
}

// back gives the function that it gets, which is of the translated code.
//
//lean:trusted
func back(g func([]byte)) func([]byte) { return func(b []byte) { g(b) } }

// sum reads what the iterator gives, and copies it.
//
//lean:trusted
func sum(g func(func([]byte) bool)) (n int, all []byte) {
	for b := range g {
		size := func() int { return len(b) }
		n += size()
		all = append(all, b...)
		c := slices.Clone(b)
		if len(c) > 0 {
			c[0] = 7
		}
	}
	return n, all
}

// lines gives the lines of its own slice to the library.
//
//lean:trusted
func lines(g func([]byte)) func([]byte) int {
	n := 0
	for b := range bytes.Lines([]byte("a")) {
		c, _ := io.ReadAll(bytes.NewReader(b))
		n += len(c)
	}
	if g != nil {
		g(nil)
	}
	return func(b []byte) int { return n + len(b) }
}

// Runs calls them.
//
//lean:may_panic
//lean:ensures r == 1
func Runs() (r byte) {
	b := []byte{1}
	n := inside()
	_ = n(b)
	m := lines(nil)
	_ = m(b)
	f := back(func(s []byte) { _ = len(s) })
	f(b)
	_, _ = sum(func(yield func([]byte) bool) { yield(b) })
	return b[0]
}

// Text writes a strings.Builder through an interface: no method of it can put a function in it.
//
//lean:may_panic
func Text() string {
	var x strings.Builder
	var w interface{ WriteString(string) (int, error) } = &x
	w.WriteString("a")
	return x.String()
}
