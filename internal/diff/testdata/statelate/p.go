// Package statelate stores a value that the model does not know in the state of
// the package: the later calls of Get, Last and Below have another state than in
// Go, which is not a difference of the model (issue #866).
package statelate

import "math"

var (
	total int
	last  float64
)

func Add(n int) { total += n % 100 }

func Get() int { return total }

func Erf(n int) float64 {
	last = math.Erf(float64(n % 3))
	if last > 0.5 {
		total += 7
	}
	return last
}

func Last() float64 { return last }

func Below(n int) bool { return n%3 < total }

func Panic(n int) int {
	total++
	if n < 0 {
		panic("negative")
	}
	return total
}

// Less panics in a model whose < is <=.
func Less(n int) int {
	m := n
	if m < n {
		panic("comparison must fail")
	}
	return total
}
