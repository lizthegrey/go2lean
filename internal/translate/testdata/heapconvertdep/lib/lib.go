// Package lib has two //lean:heap types with the same fields, and one with fields of its own.
package lib

//lean:heap
type A struct{ N int }

//lean:heap
type B struct{ N int }

//lean:requires p != nil && q != nil
//lean:ensures r == 1
func Both(p *A, q *B) (r int) {
	p.N = 1
	q.N = 2
	return p.N
}

//lean:heap
type hidden struct{ S string }

//lean:heap
type Shown struct{ S string }

func NewHidden() *hidden { return &hidden{} }

//lean:heap
type Only struct{ X, Y int }
