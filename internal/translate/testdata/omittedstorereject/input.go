// Package omittedstorereject has functions that go2lean leaves out of the model, and that
// give a package-level variable memory that other code has too (issue #1431).
package omittedstorereject

import (
	"bytes"
	"errors"
	"flag"
)

var cur []byte

// SetCur keeps the slice of its caller.
func SetCur(b []byte) { cur = b }

//lean:ensures true
func bump() {
	if len(cur) > 0 {
		cur[0]++
	}
}

// F gives 1 in Go after SetCur(b).
//
//lean:requires len(b) == 1
//lean:ensures r == 0
func F(b []byte) (r byte) {
	b[0] = 0
	bump()
	return b[0]
}

type state struct{ b []byte }

var field state

func SetField(b []byte) { field.b = b }

//lean:ensures true
func Field() int { return len(field.b) }

var made []byte

// Make gives its caller the slice too.
func Make() []byte {
	x := make([]byte, 1)
	made = x
	return x
}

//lean:ensures true
func Made() int { return len(made) }

var conv []byte

// Convert gets the slice in a type parameter.
func Convert[S ~[]byte](b S) { conv = []byte(b) }

//lean:ensures true
func Conv() int { return len(conv) }

var pair []byte

func two(b []byte) ([]byte, error) { return b, errors.New("two") }

func SetPair(b []byte) (err error) {
	pair, err = two(b)
	return err
}

//lean:ensures true
func Pair() int { return len(pair) }

var lit []byte

// Setter gives a function that keeps its argument.
var Setter = func(b []byte) { lit = append(b, 1) }

func ResetLit() { lit = nil }

//lean:ensures true
func Lit() int { return len(lit) }

type both struct{ a, b []byte }

var twice both

// Twice gives two fields the same slice.
func Twice() {
	x := make([]byte, 1)
	twice = both{x, x}
}

//lean:ensures true
func Both() int { return len(twice.a) + len(twice.b) }

var slots [2][]byte

func Slots() {
	x := make([]byte, 1)
	for i := 0; i < 2; i++ {
		slots[i] = x
	}
}

//lean:ensures true
func Slot() int { return len(slots[0]) }

var gen []byte

// Generic keeps a slice whose type is a type parameter.
func Generic[S ~[]byte](b S) { gen = b }

//lean:ensures true
func Gen() int { return len(gen) }

var genLit state

// GenericField puts it in a struct.
func GenericField[S interface{ ~[]byte }](b S) { genLit = state{b} }

//lean:ensures true
func GenLit() int { return len(genLit.b) }

type holder struct{ buf [4]byte }

var arr []byte

// Use gives the memory of the array itself.
func (h *holder) Use() { arr = h.buf[:] }

//lean:ensures true
func Arr() int { return len(arr) }

var arrAppend []byte

func (h *holder) Append() { arrAppend = append(h.buf[:0], 1) }

//lean:ensures true
func ArrAppend() int { return len(arrAppend) }

var arrLocal []byte

func Local(p *[4]byte) {
	x := (*p)[:]
	arrLocal = x
}

//lean:ensures true
func ArrLocal() int { return len(arrLocal) }

var arrCall []byte

func Cut(h *holder) { arrCall, _ = bytes.CutSuffix(h.buf[:], nil) }

//lean:ensures true
func ArrCall() int { return len(arrCall) }

var arrOwn []byte

// Own gives its caller the array too.
func Own() *[4]byte {
	var a [4]byte
	arrOwn = a[:]
	return &a
}

//lean:ensures true
func ArrOwn() int { return len(arrOwn) }

var args []string

// Args gets the slice that each caller of flag.Args gets.
func Args() { args = flag.Args() }

//lean:ensures true
func NumArgs() int { return len(args) }

var named []byte

// Named gives its caller the slice in a named result.
func Named() (x []byte) {
	x = make([]byte, 1)
	named = x
	return
}

//lean:ensures true
func LenNamed() int { return len(named) }

var arrParam []byte

type paramHolder[A ~[1]byte] struct{ buf A }

func (h *paramHolder[A]) Use() { arrParam = h.buf[:] }

//lean:ensures true
func ArrParam() int { return len(arrParam) }
