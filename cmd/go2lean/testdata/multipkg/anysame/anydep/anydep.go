// Package anydep has types with the names of the other anydep.
package anydep

type Kind int

type P struct {
	X int
	K Kind
}

func IsP(x any) bool { _, ok := x.(P); return ok }

func Mk(n int) any { return P{n, 1} }
