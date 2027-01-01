// Package heapconvertgeneric has code that go2lean leaves out and that gives a node of a
// generic //lean:heap type the type of another instance (issue #1730).
package heapconvertgeneric

// No field has the type parameter, so all the instances have the same fields.
//
//lean:heap
type cell[T any] struct{ n int }

func set[T any](c *cell[T], n int) {
	if c != nil {
		c.n = n
	}
}

func get[T any](c *cell[T]) int {
	if c == nil {
		return 0
	}
	return c.n
}

//lean:ensures true
func f(p *cell[int], q *cell[int64]) int {
	set(p, 1)
	set(q, 2)
	return get(p)
}

func F(ch chan int) int {
	<-ch
	p := &cell[int]{}
	return f(p, (*cell[int64])(p))
}

// A field of the type parameter has the fields of a marked type in one instance.
type pair struct{ x, y uint8 }

//lean:heap
type box[T any] struct {
	v T
	n int
}

//lean:heap
type node struct{ x, y uint8 }

//lean:requires p != nil
func (p *node) Get() uint8 { return p.x }

func Part() *node {
	p := &box[pair]{}
	return (*node)(&p.v)
}
