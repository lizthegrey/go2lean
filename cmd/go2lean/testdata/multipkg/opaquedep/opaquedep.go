// Package opaquedep has functions whose results the model does not know, for
// opaqueuse.
package opaquedep

import (
	"math"
	"sort"

	"example.com/multipkg/matches"
)

type T struct{ N int }

func Erf(n int) float64 { return math.Erf(0.5) + float64(n-n) }

// Sort has an order of equal elements that Go does not promise.
func Sort(xs []int) []int {
	ys := append([]int(nil), xs...)
	sort.Slice(ys, func(i, j int) bool { return ys[i]/10 < ys[j]/10 })
	return ys
}

func (t T) exists() []int { return Sort([]int{t.N, 1, 2}) }

func (t T) Sorted() []int { return t.exists() }

func Far(n int) float64 { return matches.Erf(n) }

func Next(n int) int { return n + 1 }
