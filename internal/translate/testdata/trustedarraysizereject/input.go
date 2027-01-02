// Package trustedarraysizereject has //lean:trusted functions whose contracts read an array
// that go2lean cannot give its size: it is not a place at the call (issue #1263).
package trustedarraysizereject

//lean:heap
type node struct {
	a    [4]int
	next *node
}

type holder struct{ n *node }

type tree struct {
	a    [4]int
	next *tree
}

//lean:trusted
//lean:requires len(ns) == 1 && ns[0] != nil
//lean:ensures r == ns[0].a && len(r) == 4
func Elem(ns []*node) (r [4]int) { return ns[0].a }

//lean:trusted
//lean:requires len(ns) == 1 && ns[0] != nil
//lean:ensures i < 4 ==> r == ns[0].a[i]
func Index(ns []*node, i uint8) (r int) { return ns[0].a[i&3] }

// Result gives back a node from before the call.
//
//lean:trusted
//lean:requires n != nil
//lean:ensures r == n && s == r.a && len(s) == 4
func Result(n *node) (r *node, s [4]int) { return n, n.a }

// Next writes the address of the node, and its array is the one from before the call.
//
//lean:trusted
//lean:requires n != nil && m != nil
//lean:ensures n.next == m && s == n.next.a && len(s) == 4
func Next(n, m *node) (s [4]int) { n.next = m; return m.a }

//lean:trusted
//lean:requires h != nil && m != nil
//lean:ensures h.n == m && s == h.n.a && len(s) == 4
func Field(h *holder, m *node) (s [4]int) { h.n = m; return m.a }

//lean:trusted
//lean:requires f != nil
//lean:ensures r == f() && len(r) == 4
func Func(f func() [4]int) (r [4]int) { return f() }

//lean:trusted
//lean:requires f != nil
//lean:ensures i < 4 ==> r == f()[i]
func FuncIndex(f func() [4]int, i uint8) (r int) { return f()[i&3] }

//lean:trusted
//lean:requires len(ts) == 1
//lean:ensures i < 4 ==> r == ts[0].a[i]
func Recursive(ts []tree, i uint8) (r int) { return ts[0].a[i&3] }

// Fine reads no array of these nodes and functions, but elements at constant indexes, and
// a len, which is a constant.
//
//lean:trusted
//lean:requires len(ns) == 1 && ns[0] != nil && f != nil
//lean:ensures r == ns[0].a[1] && s == f()[2] && len(ns[0].a) == 4 && returns(f())
func Fine(ns []*node, f func() [4]int) (r, s int) { return ns[0].a[1], f()[2] }
