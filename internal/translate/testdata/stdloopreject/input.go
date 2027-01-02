package stdloopreject

import (
	"slices"
	"strings"
)

//lean:ensures true
func Defer(s string) (n int) {
	for line := range strings.Lines(s) {
		defer func() { n += len(line) }()
	}
	return n
}

//lean:ensures true
func Assign(s string) string {
	line := ""
	for line = range strings.Lines(s) {
	}
	return line
}

// Write changes the slice through a chunk.
//
//lean:ensures true
func Write(s []int) {
	for c := range slices.Chunk(s, 2) {
		c[0] = 1
	}
}

type T struct {
	s []int
	n int
}

//lean:requires t != nil
func (t *T) cut() int { t.s = nil; return 2 }

//lean:requires t != nil
func (t *T) get() []int { t.n = 9; return t.s }

// Go does not say if it reads t.s before or after the call, and it reads it
// after: the loop has no chunk.
//
//lean:requires t != nil
func SizeFirst(t *T) (n int) {
	for range slices.Chunk(t.s, t.cut()) {
		n = 1
	}
	return n
}

//lean:requires t != nil
func SliceFirst(t *T) (n int) {
	for range slices.Chunk(t.get(), t.n) {
		n = 1
	}
	return n
}

func two() ([]int, int) { return nil, 1 }

// Two gives both arguments with one call.
//
//lean:ensures true
func Two() (n int) {
	for range slices.Chunk(two()) {
		n++
	}
	return n
}
