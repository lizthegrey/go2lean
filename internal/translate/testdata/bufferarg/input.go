package bufferarg

import (
	"bytes"
	"strings"
)

// A function that writes a *strings.Builder or a *bytes.Buffer does not keep
// the pointer, so the caller can give the address of a variable.

func add(out *strings.Builder, s string) { out.WriteString(s) }

func all(out *strings.Builder, xs []string) {
	for _, x := range xs {
		out.WriteByte('-')
		add(out, x)
	}
}

//lean:ensures true
func Join(xs []string) string {
	var out strings.Builder
	all(&out, xs)
	add(&out, "!")
	return out.String()
}

func frame(b *bytes.Buffer, p []byte, r rune) {
	b.Write(p)
	b.WriteRune(r)
}

// The elements of p are copied into the buffer, so a write after the call does
// not change it.
//
//lean:requires len(p) > 0
func Frame(p []byte) string {
	var b bytes.Buffer
	frame(&b, p, 'x')
	p[0] = 0
	frame(&b, p, 'y')
	return b.String()
}

type doc struct{ out strings.Builder }

//lean:requires d != nil
func (d *doc) Line(s string) {
	add(&d.out, s)
	add(&d.out, "\n")
}

func clear(b *bytes.Buffer) int {
	n := b.Len()
	b.Reset()
	return n
}

//lean:ensures true
func Size(s string) int {
	b := bytes.NewBufferString(s)
	frame(b, nil, 'z')
	return clear(b)
}

// Grow reads an input, and the model of the literal is a function that can do
// it (issue #482).
//
//lean:ensures true
func GrowLit() int {
	var b bytes.Buffer
	f := func() { b.Grow(1024) }
	f()
	return b.Len()
}
