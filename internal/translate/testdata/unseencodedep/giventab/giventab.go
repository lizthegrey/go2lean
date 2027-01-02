// Package giventab calls a function in a variable of package give. For go2lean it can be each
// function of that package, and one of them reads Reg, which changes and is in no model. So count is
// an input, and cannot give a function (issue #1897).
package giventab

import "unseencodedep/give"

//lean:trusted
func count() func([]byte) int {
	x := []byte{1}
	give.Tab[0](x)
	n := len(give.Tab)
	return func(b []byte) int { return n + len(b) }
}

func F() int { return count()(nil) }
