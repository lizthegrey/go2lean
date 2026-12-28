// Package user calls a function of a package that imports a Lean module.
package user

import "example.com/leanimport/good"

// G calls F.
//
//lean:ensures result <= len(s)
func G(s []byte) int { return good.F(good.Table{}, s) }
