// Package gen has generic nodes, as the package internal of golang-lru (issue #1902).
package gen

//lean:heap
type Node[T any] struct {
	Val  T
	next *Node[T]
}

//lean:heap
type Stack[T any] struct {
	top *Node[T]
	n   int
}

func New[T any]() *Stack[T] { return &Stack[T]{} }

//lean:may_panic
func (s *Stack[T]) Push(v T) *Node[T] {
	s.top = &Node[T]{Val: v, next: s.top}
	s.n++
	return s.top
}

//lean:may_panic
func (s *Stack[T]) Pop() (v T, ok bool) {
	if s.top == nil {
		return v, false
	}
	v = s.top.Val
	s.top = s.top.next
	s.n--
	return v, true
}

//lean:may_panic
func (s *Stack[T]) Len() int { return s.n }
