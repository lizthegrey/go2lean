// Package shapes has a type with the method of an interface of package known.
package shapes

type Circle struct{ R int }

func (c Circle) Area() int { return 3 * c.R }

func Give(n int) any { return Circle{n} }

type E struct{ N int }

func (e E) Error() string { return "e" }
