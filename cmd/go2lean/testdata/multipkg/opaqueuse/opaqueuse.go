// Package opaqueuse gets results that the model does not know from the packages
// that it imports: run-diff must not count them as compared (issue #812), nor as
// differences (issue #761).
package opaqueuse

import (
	"example.com/multipkg/matches"
	"example.com/multipkg/opaquedep"
)

func Erf(n int) float64 { return opaquedep.Erf(n) }

func Far(n int) float64 { return opaquedep.Far(n) }

func Same(n int) float64 { return matches.Same(n) }

func Sort(xs []int) []int { return opaquedep.Sort(xs) }

func Method(n int) []int { return opaquedep.T{N: n}.Sorted() }

// Next is known: the 8 calls that agree.
func Next(n int) int { return opaquedep.Next(n) }
