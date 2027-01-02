// Package top uses a mid.Box, as the root package of golang-lru uses a simplelru.LRU.
package top

import (
	"example.com/copynodes/gen"
	"example.com/copynodes/mid"
)

type Cache[T any] struct {
	b    *mid.Box[T]
	hits int
}

func New[T any](size int) *Cache[T] { return &Cache[T]{b: mid.New[T](size, nil)} }

//lean:requires c != nil && c.b != nil
//lean:may_panic
func (c *Cache[T]) Add(v T) bool { return c.b.Add(v) }

//lean:requires c != nil && c.b != nil
//lean:may_panic
func (c *Cache[T]) Take() (T, bool) {
	v, ok := c.b.Take()
	if ok {
		c.hits++
	}
	return v, ok
}

// Two has a cache at each of two instances.
//
//lean:may_panic
func Two(a int, b int64) (int, int64, int) {
	c, d := New[int](2), New[int64](1)
	c.Add(a)
	c.Add(a + 1)
	c.Add(a + 2)
	d.Add(b)
	d.Add(b + 1)
	x, _ := c.Take()
	y, _ := d.Take()
	_, ok := d.Take()
	n := c.b.Len()
	if ok {
		n = -1
	}
	return x, y, n*10 + c.hits
}

// Shared reaches one stack through the box and with gen itself.
//
//lean:may_panic
func Shared(a, b int) (int, int) {
	x := mid.New[int](5, nil)
	s := x.Stack()
	s.Push(a)
	t := gen.New[int]()
	t.Push(9)
	x.Add(b)
	v, _ := s.Pop()
	s.Push(7)
	w, _ := x.Take()
	return v*100 + w, x.Len()*10 + t.Len()
}

// Pairs has two boxes in a struct, and one of them twice.
//
//lean:may_panic
func Pairs(a, b int) int {
	x, y := mid.New[int](3, nil), mid.New[int](3, nil)
	p := mid.Pair[int]{A: x, B: y}
	if a > b {
		p.B = x
	}
	p.A.Add(a)
	p.B.Add(b)
	v, _ := p.A.Take()
	return v*10 + p.B.Len()
}
