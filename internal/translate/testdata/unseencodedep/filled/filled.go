// Package filled gives its caller a function that a function value of package fill put in a
// local variable (issue #1393).
package filled

import "unseencodedep/fill"

//lean:trusted
func Get() func([]byte) {
	var h fill.Hook
	fill.It(&h)
	return h.F
}
