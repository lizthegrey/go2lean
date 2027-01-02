// Package mem gives the memory of a package-level variable to function values of package
// give and of its own trusted function (issue #1351).
package mem

import "unseencodedep/give"

var t [1]byte

func each(f func([]byte)) { give.Call(f, t[:]) }

func got() {
	f := give.Get()
	if f != nil {
		f(t[:])
	}
}

//lean:trusted
func set() { each(func(s []byte) { s[0] = 7 }) }

// F gives 7 in Go.
//
//lean:ensures r == 0
func F() (r byte) { set(); got(); return t[0] }
