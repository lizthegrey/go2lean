// Package badcmps has the functions of another package that cannot be a value.
package badcmps

import "example.com/multipkg/cmps"

func Writes() func([]int) { return cmps.Put }

func State() func(int) int { return cmps.Count }

func Variadic() func(...int) int { return cmps.Len }

func Generic() func(int) int { return cmps.Same[int] }

func LeftOut() func(chan int) int { return cmps.Waits }

func Inferred() func(int) int { return cmps.Same }

func Bound(t cmps.T) func(int) int { return t.Get }

var Global = cmps.Less

// Recovers stops the panic in Go. With a literal that calls Stop, it would not.
func Recovers() {
	f := cmps.Stop
	defer f()
	panic("x")
}
