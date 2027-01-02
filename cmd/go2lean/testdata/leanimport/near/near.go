// Package near divides, and calls a package whose Lean module changes the division.
package near

import "example.com/leanimport/quiet"

// F gives the end of s, and not its half, with the division of the module.
//
//lean:ensures result == len(s)
func F(s []byte) int { return quiet.End(s) / 2 }
