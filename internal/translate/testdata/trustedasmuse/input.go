// Package p calls a function with no body from a function that is translated.
package p

import "fmt"

func fill(dst []byte, v byte)

//lean:trusted
//lean:ensures len(dst) == len(old(dst))
func Fill(dst []byte, v byte) { fill(dst, v) }

//lean:ensures len(b) == len(old(b))
func Twice(b []byte) {
	Fill(b, 1)
	fill(b, 2)
}

func wipe(dst []byte)

//lean:trusted
//lean:ensures len(dst) == len(old(dst))
func Wipe(dst []byte) { wipe(dst) }

// helper has no contract, but Reached has one and calls it.
func helper(b []byte) { wipe(b) }

//lean:ensures len(b) == len(old(b))
func Reached(b []byte) { helper(b) }

//go:noescape
func set(dst []byte)

//lean:trusted
//lean:ensures len(dst) == len(old(dst))
func Set(dst []byte) { set(dst) }

var n, twice int

// The init function reaches set through early, and the next one reads what it
// wrote.
func init() { early() }

func early() {
	b := []byte{0}
	set(b)
	n = int(b[0])
}

func init() { twice = n * 2 }

//lean:ensures result == 0
func Early() int { return twice }

//go:noescape
func reset(dst []byte)

//lean:trusted
//lean:ensures len(dst) == len(old(dst))
func Reset(dst []byte) { reset(dst) }

type buf struct{ b []byte }

// String is a method that fmt calls for the initial value of a variable.
func (b buf) String() string { reset(b.b); return "" }

var _ = fmt.Sprint(buf{})

//go:noescape
func clean(dst []byte)

//lean:trusted
//lean:ensures len(dst) == len(old(dst))
func Clean(dst []byte) { clean(dst) }

type word struct{ N int }

func (w word) String() string { clean([]byte{0}); return "" }

type line struct{ W word }

var first line

// The init function names only first: fmt calls the String method of its field.
func init() { _ = fmt.Sprint(first) }
