// Package unseenresult calls function values that go2lean does not see, in functions of the heap
// (TestUnseenResult). The model has them as unknown for a proof, and runs them as Go does.
package unseenresult

//lean:heap
type Node struct {
	N    int8
	L, R *Node
}

//lean:heap
type item[T any] struct {
	v    T
	next *item[T]
}

type order struct{ less func(a, b int8) bool }

var calls int

//lean:may_panic
func (o order) find(n *Node, k int8, d int) *Node {
	//lean:decreases d
	for ; d > 0 && n != nil; d-- {
		calls++
		if o.less(k, n.N) {
			n = n.L
		} else if o.less(n.N, k) {
			n = n.R
		} else {
			return n
		}
	}
	return nil
}

// Find writes the node that it finds.
//
//lean:may_panic
func Find(n *Node, k int8, up bool) (bool, int) {
	calls = 0
	o := order{func(a, b int8) bool { return a < b }}
	if !up {
		o.less = func(a, b int8) bool { return b < a }
	}
	m := o.find(n, k, 4)
	if m != nil {
		m.N++
	}
	return m != nil, calls
}

//lean:may_panic
func each(n *Node, f func(int8) int8, left func(int8) bool, d int) {
	//lean:decreases d
	for ; d > 0 && n != nil; d-- {
		v := f(n.N)
		n.N = v
		if left(v) {
			n = n.L
		}
	}
}

// Divide panics in the function for a zero.
//
//lean:may_panic
func Divide(n *Node, k int8) int8 {
	each(n, func(x int8) int8 { return k / x }, func(v int8) bool { return v > 1 }, 2)
	if n == nil {
		return 0
	}
	return n.N
}

//lean:may_panic
func index[T any](p *item[T], v T, eq func(a, b T) bool) int {
	i := 0
	//lean:decreases length(p)
	for ; p != nil; p = p.next {
		if eq(p.v, v) {
			return i
		}
		i++
	}
	return -1
}

func push[T any](p *item[T], v T) *item[T] { return &item[T]{v: v, next: p} }

// Index makes the list: run-diff gives no generic node.
//
//lean:may_panic
func Index(a, b, v, mod int8) int {
	p := push(push(nil, b), a)
	return index(p, v, func(a, b int8) bool { return a%mod == b%mod })
}

// Nil calls a nil function.
//
//lean:may_panic
func Nil(n *Node, d int) int {
	each(n, nil, nil, d)
	return 1
}
