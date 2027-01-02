// Package matches has the name of a Lean token, and functions whose results the
// model does not know, for opaqueuse.
package matches

import "math"

func Erf(n int) float64 { return math.Erf(0.5) + float64(n-n) }

// Same does not use its parameter.
func Same(n int) float64 { return math.Erf(0.5) }
