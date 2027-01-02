// Package use converts pointers to the //lean:heap types of another package (issue #1730).
// The error is not in F or G, which are left out.
package use

import "example.com/heapconvertdep/lib"

func F() int {
	p := &lib.A{}
	return lib.Both(p, (*lib.B)(p))
}

func G() string { return (*lib.Shown)(lib.NewHidden()).S }

//lean:ensures r == 1
func One() (r int) { return 1 }
