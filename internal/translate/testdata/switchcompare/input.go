package switchcompare

import (
	"errors"
	"io"
	"reflect"
)

// A case of a switch with a tag is the comparison tag == case (issue #1142).

// NaN is not equal to itself.
func Self(a float64) bool {
	switch a {
	case a:
		return true
	}
	return false
}

func Float(a, b float64) int {
	switch a {
	case 0:
		return 0
	case 1.5, b:
		return 1
	}
	return 2
}

func Float32(a float32) int {
	switch a + 1 {
	case 0.1, 2:
		return 1
	}
	return 0
}

var ErrA = errors.New("a")

// A sentinel, as in err == io.EOF.
func Sentinel(err error) int {
	switch err {
	case ErrA:
		return 1
	case io.EOF, io.ErrUnexpectedEOF:
		return 2
	}
	return 0
}

type Pt struct{ X, Y int }

func Struct(a, b Pt) bool {
	switch a {
	case b, Pt{1, 2}:
		return true
	}
	return false
}

//lean:heap
type Node struct {
	V    int
	Next *Node
}

// The addresses of the heap have identity.
func Heap(a, b *Node) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func Type(n int) bool {
	switch reflect.TypeOf(n) {
	case reflect.TypeOf("a"):
		return true
	}
	return false
}

type Kind string

const K Kind = "k"

func Generic[T comparable](a, b T) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func Use(a, b int) bool { return Generic(a, b) }

func f(n int) int { return 10 / n }

// The cases with a call that can panic, a constant tag, and other tags.
func Others(k Kind, n int, c byte, ok bool) int {
	switch k {
	case K, "x":
		return 1
	}
	switch n {
	case 1, f(n):
		return 2
	}
	switch c {
	case 'a', 'b':
		return 3
	}
	switch ok {
	case n > 3:
		return 4
	}
	switch true {
	case n > 1, ok:
		return 5
	}
	switch 7 {
	case n:
		return 6
	}
	switch {
	case n > 2, ok:
		return 7
	}
	switch x := n % 3; x {
	case 2:
		return 8
	}
	return 0
}

// case nil of a switch on an error is err == nil.
//
//lean:ensures (result == 0) == (err == nil)
func NilError(err error) int {
	switch err {
	case ErrA:
		return 1
	case nil:
		return 0
	case io.EOF:
		return 2
	}
	return 3
}
