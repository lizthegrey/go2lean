// Package givenok gives its caller a function of package give that only reads its argument
// (issue #1393).
package givenok

import "unseencodedep/give"

//lean:trusted
func size() func([]byte) int { return give.Size }

//lean:may_panic
//lean:ensures r == 1
func F() (r byte) {
	b := []byte{1}
	f := size()
	_ = f(b)
	return b[0]
}
