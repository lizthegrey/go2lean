// Package far divides, and the module comes from a package that package between calls.
package far

import "example.com/leanimport/between"

// F gives the end of s with the division of the module.
//
//lean:ensures true
func F(s []byte) int { return between.End(s) / 2 }
