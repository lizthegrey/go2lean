// Package unknown uses the value of an assertion that a type of another package can
// give, for which the interface has no case.
package unknown

import "example.com/anycross/shapes"

type Shape interface{ Area() int }

type Sq struct{ S int }

func (s Sq) Area() int { return s.S }

func Value(n int) int {
	var x any = Sq{n}
	if n > 2 {
		x = shapes.Circle{R: n}
	}
	if s, ok := x.(Shape); ok {
		return s.Area()
	}
	return -1
}

func Err(x any) bool { _, ok := x.(shapes.E); return ok }
