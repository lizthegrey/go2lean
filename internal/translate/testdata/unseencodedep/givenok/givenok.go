// Package givenok gives its caller a function of package give that only reads its argument
// (issue #1393).
package givenok

import "unseencodedep/give"

//lean:trusted
func size() func([]byte) int { return give.Size }

// count calls the functions of package give, and gives none of them.
//
//lean:trusted
func count() func([]byte) int {
	x := []byte{1}
	give.Tab[0](x)
	h := give.New()
	h.F(x)
	n := give.New().Len() + give.St.Len() + give.St.N + len(give.Tab) + give.As[int](1)
	give.Set(&n, any(n+1))
	n += give.Mk().Len() + give.Twice(give.St.N)
	return func(b []byte) int { return n + len(b) }
}

//lean:may_panic
//lean:ensures r == 1
func F() (r byte) {
	b := []byte{1}
	f := size()
	_ = f(b)
	g := count()
	_ = g(b)
	return b[0]
}
