// Package given gives its caller functions of package give that write their argument
// (issue #1393).
package given

import "unseencodedep/give"

//lean:trusted
func Named() func([]byte) { return give.Fill }

//lean:trusted
func Result() func([]byte) { return give.Left() }

//lean:trusted
func Argument(g func(func([]byte))) { give.Run(g) }

//lean:trusted
func Variable() func([]byte) { return give.Var }

//lean:trusted
func Hidden() func([]byte) { return give.Hidden() }

//lean:trusted
func Chain() func([]byte) { return give.Chain() }

// F gives 7 in Go.
//
//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	b := []byte{0}
	f := Result()
	f(b)
	return b[0]
}
