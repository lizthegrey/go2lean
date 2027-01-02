// Package gen has a generic //lean:heap type, and the only code that names an instance of it.
package gen

type Plain struct{ N int }

//lean:heap
type B struct{ N int }

//lean:heap
type G[T comparable] struct {
	V T
	K int
}

//lean:requires p != nil
func set[T comparable](p *G[T], x T) { p.V = x }

func has[T comparable](p *G[T], x T) bool { return p != nil && p.V == x }

//lean:requires p != nil && q != nil
func Both(p *G[Plain], q *B) bool {
	set(p, Plain{1})
	q.N = 2
	return has(p, Plain{1})
}

func NewG() *G[Plain] { return &G[Plain]{} }
