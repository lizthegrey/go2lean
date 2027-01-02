// Package user calls a function of a package that imports a Lean module.
package user

import "example.com/leanimport/good"

// G calls F.
//
//lean:ensures result <= len(s)
func G(s []byte) int { return good.F(good.Table{}, s) }

// Within has a contract with a definition of its own, which names a definition of package good.
//
//lean:requires fits(s, n)
//lean:ensures fits(s, result)
func Within(s []byte, n int) int { return n }

// fits says that n is a position in s, or its end.
//
//lean:def good.within s n
func fits(s []byte, n int) bool { return 0 <= n && n <= len(s) }
