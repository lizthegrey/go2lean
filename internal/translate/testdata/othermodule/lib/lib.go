// Package lib is a package of another module than the package that uses it.
package lib

// Max is a constant: go2lean uses its value.
const Max = 10

// Default is a variable of the package.
var Default = 3

// Point is a struct type.
type Point struct{ X, Y int }

// ID is a named type.
type ID int

// Parse gives the value of a digit.
func Parse(s string) int {
	if len(s) == 1 && s[0] >= '0' && s[0] <= '9' {
		return int(s[0] - '0')
	}
	return -1
}

// Sum gives the sum of the coordinates.
func (p Point) Sum() int { return p.X + p.Y }

// Shape is an interface.
type Shape interface{ Area() int }

// Get gives back v.
func Get(v any) any { return v }

// Box has a value.
type Box struct{ X any }

// Get gives the value.
func (b Box) Get() any { return b.X }
