// Package memok gives the memory of a package-level variable to a literal through package
// give (issue #1351).
package memok

import "unseencodedep/give"

var t [1]byte

func look() { give.Call(func(s []byte) { _ = len(s) }, t[:]) }

//lean:ensures r == 0
func F() (r byte) { look(); return t[0] }
