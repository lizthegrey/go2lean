package stdloop

import (
	"slices"
	"strings"
)

// Issue #45: a range over strings.Lines and slices.Chunk is a loop over the
// same elements, with no model of its own.

// Count gives the number of lines that are not empty.
//
//lean:requires len(s) <= 1<<30
//lean:ensures 0 <= result
func Count(s string) int {
	n := 0
	//lean:invariant 0 <= n && n <= iterations()
	for line := range strings.Lines(s) {
		if line == "\n" {
			continue
		}
		n++
	}
	return n
}

// Longest has a return in the loop.
//
//lean:requires len(s) <= 1<<30
func HasLong(s string) bool {
	for line := range strings.Lines(s) {
		if len(line) > 80 {
			return true
		}
	}
	return false
}

// Widest gives the length of the longest chunk.
//
//lean:requires n >= 1
//lean:ensures 0 <= result && result <= n
func Widest(s []int, n int) int {
	m := 0
	//lean:invariant 0 <= m && m <= n
	for c := range slices.Chunk(s, n) {
		m = max(m, len(c))
	}
	return m
}

// Chunks has a chunk in a chunk, and a size that is a constant.
//
//lean:ensures true
func Chunks(s []int) int {
	t := 0
	for c := range slices.Chunk(s, 10) {
		for range slices.Chunk(c, 3) {
			t += len(c)
		}
	}
	return t
}
