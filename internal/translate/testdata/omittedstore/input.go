// Package omittedstore has functions that go2lean leaves out of the model, and that give a
// package-level variable new memory (issue #1431).
package omittedstore

import (
	"bytes"
	"maps"
	"os"
	"slices"
	"strings"
)

var cur []byte

func Clone(b []byte) { cur = slices.Clone(b) }

func Copy(b []byte) {
	x := make([]byte, len(b))
	copy(x, b)
	for i := range x {
		x[i]++
	}
	cur = x
}

func Filter(b []byte) {
	var x []byte
	for _, v := range b {
		if v > 0 {
			x = append(x, v)
		}
	}
	cur = x
}

func Add(b []byte) { cur = append(cur, b...) }

func New(b []byte) { cur = append([]byte(nil), b...) }

func Text(s string) { cur = []byte(s) }

func Reset() { cur = nil }

func Read() (err error) {
	cur, err = os.ReadFile("a")
	return err
}

//lean:ensures true
func bump() {
	if len(cur) > 0 {
		cur[0]++
	}
}

//lean:requires len(b) == 1
//lean:ensures r == 0
func F(b []byte) (r byte) {
	b[0] = 0
	bump()
	return b[0]
}

type state struct {
	words []string
	n     int
}

var words state

func Split(s string) { words = state{words: strings.Split(s, ","), n: 1} }

//lean:ensures true
func Words() int { return len(words.words) }

var slots [2][]byte

// Slots gives each place a slice of its own.
func Slots(b []byte) {
	for i := 0; i < 2; i++ {
		slots[i] = slices.Clone(b)
	}
	slots[0] = bytes.Clone(b)
}

//lean:ensures true
func Slot() int { return len(slots[0]) }

var table = map[int]int{}

func SetTable(m map[int]int) { table = maps.Clone(m) }

func NewTable() { table = make(map[int]int) }

//lean:ensures true
func Table() int { return len(table) }

func Head(n int) {
	x := make([]byte, n)
	cur = x[:n/2]
}
