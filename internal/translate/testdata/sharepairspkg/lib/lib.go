// Package lib has functions whose results share memory (issue #913).
package lib

type Stack[T any] struct{ Items []T }

func (s *Stack[T]) Push(v T) { s.Items = append(s.Items, v) }

func Two() ([]int, []int) {
	s := make([]int, 1)
	return s, s
}

func Own() ([]int, []int) { return make([]int, 1), make([]int, 1) }

// Rows has elements that Pop moves (issue #963).
type Rows struct{ Items [][]int }

func (r *Rows) Pop() { r.Items = r.Items[1:] }

func NewRows() Rows {
	s := make([]int, 1)
	return Rows{[][]int{{1}, s, s}}
}
