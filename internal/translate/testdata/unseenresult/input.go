// Package unseenresult calls function values that go2lean does not see, in functions that use
// //lean:heap nodes or a package-level variable that changes (issue #1566). The function can read
// and write them, so the result and the state are unknown after the call.
package unseenresult

//lean:heap
type Node struct {
	Key  int
	L, R *Node
}

type Tree struct {
	root *Node
	less func(a, b int) bool
}

var calls int

// Find calls a field of a struct.
//
//lean:requires d >= 0
//lean:decreases d
func (t *Tree) Find(n *Node, k, d int) *Node {
	if n == nil || d == 0 {
		return nil
	}
	if t.less(k, n.Key) {
		return t.Find(n.L, k, d-1)
	}
	if t.less(n.Key, k) {
		return t.Find(n.R, k, d-1)
	}
	return n
}

// Count calls a parameter, and its contract needs that it returns.
//
//lean:requires d >= 0
//lean:requires forall a, b int :: returns(less(a, b))
//lean:ensures n == nil ==> result == 0
//lean:decreases d
func Count(n *Node, less func(a, b int) bool, k, d int) int {
	calls++
	if n == nil || d == 0 {
		return 0
	}
	c := 0
	if less(n.Key, k) {
		c = 1
	}
	return c + Count(n.L, less, k, d-1)
}

// Each gives the nodes, and the function gives no result or a node. Each uses the state itself:
// a caller of a function with no state that runs a function value is an error.
//
//lean:may_panic
func Each(n *Node, visit func(*Node), next func(*Node) *Node, d int) *Node {
	//lean:decreases d
	for d > 0 && n != nil {
		n.Key++
		visit(n)
		n = next(n)
		d--
	}
	return n
}

// Use calls a function that calls its parameter.
//
//lean:may_panic
func Use(n *Node, visit func(*Node)) int {
	calls = 1
	Each(n, visit, func(p *Node) *Node { return nil }, 3)
	return calls
}

//lean:heap
type item[T any] struct {
	v    T
	next *item[T]
}

// has is generic: its own state is only a part of that of the package.
//
//lean:may_panic
func has[T any](p *item[T], v T, eq func(a, b T) bool) bool {
	//lean:decreases length(p)
	for ; p != nil; p = p.next {
		if eq(p.v, v) {
			return true
		}
	}
	return false
}

func text[T any](p *item[T], err error) int {
	if p == nil || err == nil {
		return 0
	}
	return len(err.Error())
}

//lean:may_panic
func UseGeneric(p *item[int], eq func(a, b int) bool, err error) (bool, int, int) {
	calls = 1
	ok := hasTwo(p, 3, 4, eq)
	c := calls
	calls = 2
	n := text(p, err)
	return ok, c, n + calls
}

// hasTwo calls a generic function with its own type parameter.
//
//lean:may_panic
func hasTwo[T any](p *item[T], v, w T, eq func(a, b T) bool) bool {
	ok := has(p, v, eq)
	return has(p, w, eq) || ok
}
