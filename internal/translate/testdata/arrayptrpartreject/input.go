// Package arrayptrpartreject has parts of an array behind a pointer where
// something else can see a write, or can keep the part.
package arrayptrpartreject

import (
	"bytes"
	"encoding/hex"
)

type hash struct {
	buf [4]byte
	n   int
}

func first(s []byte) byte { return s[0] }

func tail(s []byte) []byte { return s[1:] }

// Kept has a slice of the array over the write.
func Kept(h *hash, in []byte) byte {
	t := h.buf[1:3]
	copy(h.buf[1:], in)
	return t[0]
}

// Second writes through one of two names.
func Second(h *hash, in []byte) byte {
	p := &h.buf
	copy(p[1:], in)
	return h.buf[1]
}

// Fill writes the array, and then reads its other argument.
func (h *hash) Fill(in []byte) byte {
	copy(h.buf[1:], in)
	return in[1]
}

// Itself gives a part of the array to a method that writes the array.
func Itself(h *hash) byte { return h.Fill(h.buf[:3]) }

// Result gives a part to a function that gives it back.
func Result(p *[4]byte) byte {
	t := tail(p[1:3])
	p[2] = 7
	return t[0]
}

func grow(s []byte) int {
	s = append(s, 9)
	return len(s)
}

// Append gives a part to a function that writes the element after it.
func Append(p *[4]byte) byte {
	grow(p[:2])
	return p[2]
}

// Later reads the part at the end.
func Later(p *[4]byte) {
	defer first(p[1:3])
	p[1] = 8
}

// Unknown gives a part to a function value.
func Unknown(p *[4]byte, f func([]byte) int) int {
	p[1] = 8
	return f(p[1:3])
}

func one(p *[4]byte) int {
	p[0] = 1
	return 1
}

// Bound has a call in a bound.
func Bound(p *[4]byte, in []byte) { copy(p[one(p):], in) }

// Overlap copies a part of the array to another part.
func Overlap(p *[4]byte) { copy(p[1:], p[:3]) }

var global [4]byte

// Global writes a variable of the package.
func Global(in []byte) {
	p := &global
	copy(p[1:], in)
}

// Trim gives a part to a library function that gives it back.
func Trim(p *[4]byte) byte {
	t := bytes.TrimSpace(p[1:3])
	p[1] = 7
	return t[0]
}

// Clone gives a part to a library function that copies it: ownedView permits only
// results of a basic type, so that no list of functions has to be complete.
func Clone(p *[4]byte) byte {
	t := bytes.Clone(p[1:3])
	p[1] = 7
	return t[0]
}

// Encode gives a part to a library function that writes its other argument.
func Encode(out []byte, p *[4]byte) int { return hex.Encode(out, p[1:3]) }

// Literal reads a part in a function literal, before and after the write.
func Literal(p *[4]byte) (r byte) {
	read := func() byte { return first(p[1:3]) }
	r = read()
	p[1] = 7
	return r + read()
}

// Param reads a part of an array that belongs to a function literal.
func Param(p *[4]byte) byte {
	read := func(q *[4]byte) byte { return first(q[1:3]) }
	return read(p)
}
