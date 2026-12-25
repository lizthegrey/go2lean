package multiwriterreject

import (
	"bytes"
	"fmt"
	"io"
	"strings"
)

// The bytes that a write adds to the buffer would be lost.
func Buffer(w io.Writer) string {
	var b bytes.Buffer
	fmt.Fprint(io.MultiWriter(w, &b), "x")
	return b.String()
}

func Builder(w io.Writer) string {
	var b strings.Builder
	out := io.MultiWriter(&b, w)
	fmt.Fprint(out, "x")
	return b.String()
}

// A write to a nil writer panics.
func Nil(w io.Writer) io.Writer { return io.MultiWriter(w, nil) }

func Slice(ws []io.Writer) io.Writer { return io.MultiWriter(ws...) }

// In Go the new writer is not equal to w.
func Same(w io.Writer) bool { return io.MultiWriter(w) == w }

// A writer of the package: the model has no effect of its Write.
type count struct{ n int }

func (c *count) Write(p []byte) (int, error) { c.n += len(p); return len(p), nil }

func Own(w io.Writer) int {
	c := &count{}
	fmt.Fprint(io.MultiWriter(w, c), "x")
	return c.n
}

// A type of the program with a writer and a slice: the append of a method is
// still seen by the second name of the slice.
type rec struct {
	out io.Writer
	xs  []int
}

func (r *rec) add(x int) { r.xs = append(r.xs, x) }

func Shared(w io.Writer, xs []int) int {
	r := &rec{out: io.MultiWriter(w, w), xs: xs[:1]}
	r.add(7)
	return xs[1]
}
