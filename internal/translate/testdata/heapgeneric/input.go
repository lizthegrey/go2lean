// Package heapgeneric has generic types marked //lean:heap (issue #1566).
package heapgeneric

//lean:heap
type node[T comparable] struct {
	value T
	next  *node[T]
	kids  []*node[T]
}

type List[T comparable] struct {
	head *node[T]
	size int
}

//lean:heap
type plain struct{ n int }

type P struct{ a, b int }

var count int

// The heap of the function has the nodes of its own T.
//
//lean:requires l != nil
//lean:ensures l.head != nil
//lean:ensures l.head.value == v
func (l *List[T]) Push(v T) {
	l.head = &node[T]{value: v, next: l.head}
	l.size++
}

//lean:requires n != nil
//lean:ensures n.value == v
func set[E comparable](n *node[E], v E) { n.value = v }

//lean:requires l != nil && l.head != nil
//lean:ensures l.head.value == v
func (l *List[T]) SetTop(v T) { set(l.head, v) }

//lean:requires l.head != nil
//lean:ensures r == l.head.value
func (l List[T]) Top() (r T) { return l.head.value }

func (l *List[T]) Has(v T) bool {
	//lean:decreases length(n)
	for n := l.head; n != nil; n = n.next {
		if n.value == v {
			return true
		}
	}
	return false
}

//lean:requires n != nil
func (n *node[T]) add(k *node[T]) { n.kids = append(n.kids, k) }

// A function with type parameters that uses no generic node has the heap of the package.
func tick[T any](x T) T {
	count++
	return x
}

// Each instance has a store of its own: int and int64 are one type in Lean.
//
//lean:may_panic
func Mixed(a int, s string) (int, string, P) {
	l := List[int]{}
	m := List[int64]{}
	k := &List[string]{}
	q := List[P]{}
	p := &plain{n: a}
	l.Push(a)
	m.Push(int64(a) + 1)
	k.Push(s)
	q.Push(P{a, p.n})
	l.Push(tick(int(m.Top())))
	return l.Top(), k.Top(), q.Top()
}
