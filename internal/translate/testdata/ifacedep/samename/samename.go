// Package samename asserts to two interfaces whose methods differ only in the
// package of a type. The packages have one name.
package samename

import (
	at "example.com/ifacedep/a/t"
	bt "example.com/ifacedep/b/t"
)

func A(x any) bool {
	_, ok := x.(interface{ Get(at.T) bt.T })
	return ok
}

func B(x any) bool {
	_, ok := x.(interface{ Get(bt.T) at.T })
	return ok
}
