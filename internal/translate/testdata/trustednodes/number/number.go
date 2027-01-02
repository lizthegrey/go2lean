// Package number has a trusted function that gives a value in an interface to the library. The
// package that it imports has no node, so the function does not use its state.
package number

import (
	"fmt"

	"example.com/trustednodes/counter"
)

//lean:trusted
//lean:ensures true
func Text(n int) string {
	var x any = n
	return fmt.Sprint(x)
}

func Count() { counter.Inc() }
