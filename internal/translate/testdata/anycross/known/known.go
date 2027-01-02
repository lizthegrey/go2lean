// Package known asks if a type of another package implements an interface. The
// answer is unknown, not false (issue #1618).
package known

import (
	"fmt"

	"example.com/anycross/shapes"
)

type Shape interface{ Area() int }

type Sq struct{ S int }

func (s Sq) Area() int { return s.S }

func Local(n int) bool {
	var x any = shapes.Circle{R: n}
	_, ok := x.(Shape)
	return ok
}

func Result(n int) int {
	switch shapes.Give(n).(type) {
	case Shape:
		return 1
	}
	return 0
}

// The call is made once, outside of the match.
func Call(n int) bool {
	_, ok := shapes.Give(n).(fmt.Stringer)
	return ok
}

func Mine(n int) int {
	var x any = Sq{n}
	if s, ok := x.(Shape); ok {
		return s.Area()
	}
	return -1
}

func Theirs(x any) int {
	if c, ok := x.(shapes.Circle); ok {
		return c.R
	}
	return -1
}
