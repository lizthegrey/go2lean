// Package argsout converts a pointer to a field of an instance that only the package gen names
// (issue #1730).
package argsout

import "example.com/heapconvertdep/gen"

func F() bool {
	x := gen.NewG()
	return gen.Both(x, (*gen.B)(&x.V))
}

//lean:ensures r == 1
func One() (r int) { return 1 }
