// Package mid has the nodes of gen in a struct, and no node of its own.
package mid

import "example.com/copynodes/gen"

// Full is called if a Box is full.
type Full[T any] func(v T)

type Box[T any] struct {
	size int
	st   *gen.Stack[T]
	full Full[T]
}

// Pair has a type with a node in it.
type Pair[T any] struct {
	A, B *Box[T]
}

func New[T any](size int, full Full[T]) *Box[T] {
	return &Box[T]{size: size, st: gen.New[T](), full: full}
}

//lean:requires b != nil
//lean:may_panic
func (b *Box[T]) Add(v T) bool {
	if b.st.Len() >= b.size {
		return false
	}
	b.st.Push(v)
	return true
}

//lean:requires b != nil
//lean:may_panic
func (b *Box[T]) Take() (T, bool) { return b.st.Pop() }

//lean:requires b != nil
//lean:may_panic
func (b *Box[T]) Len() int { return b.st.Len() }

// Top makes a node that the caller can write.
//
//lean:requires b != nil
//lean:may_panic
func (b *Box[T]) Top(v T) *gen.Node[T] { return b.st.Push(v) }

func (b *Box[T]) Stack() *gen.Stack[T] { return b.st }
