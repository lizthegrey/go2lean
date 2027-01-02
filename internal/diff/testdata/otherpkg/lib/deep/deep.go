// Package deep is a package that lib imports.
package deep

// Box has the same names as a type of the package lib.
type Box struct{ N int }

func (b *Box) Add(n int) int {
	b.N += 10 * n
	return b.N
}

// Start has the name of a function of the other packages.
func Start(ch chan int) { ch <- 3 }

// Swap gives its arguments in the other order.
func Swap(a, b int) (int, int) { return b, a }
