package bufferargreject

import (
	"bytes"
	"strings"
)

// These can give a second name to the buffer or its memory.

var last *strings.Builder

func keep(b *strings.Builder) {
	b.WriteString("x")
	last = b
}

//lean:ensures true
func Keep() string {
	var b strings.Builder
	keep(&b)
	return b.String()
}

func same(b *strings.Builder) *strings.Builder {
	b.WriteString("x")
	return b
}

//lean:ensures true
func Same() string {
	var b strings.Builder
	c := same(&b)
	c.WriteString("y")
	return b.String()
}

func raw(b *bytes.Buffer) []byte {
	b.WriteString("x")
	return b.Bytes()
}

//lean:ensures true
func Raw() string {
	var b bytes.Buffer
	p := raw(&b)
	p[0] = 'z'
	return b.String()
}

// Two names for one buffer.
func two(a, b *strings.Builder) {
	a.WriteString("x")
	b.WriteString("y")
}

//lean:ensures true
func Two() string {
	var b strings.Builder
	two(&b, &b)
	return b.String()
}
