// Package usemem writes memory that another package has in an any: Go sees the write
// through both names (issue #1618).
package usemem

import "example.com/anycross/mem"

func Wrapped() int {
	s := []int{1}
	x := mem.Wrap(mem.Box{S: s})
	s[0] = 5
	return mem.First(x)
}

func Given(b mem.Box) int {
	x := mem.Id(b)
	b.S[0] = 5
	return mem.First(x)
}

func Local() int {
	b := mem.Box{S: []int{1}}
	x := mem.Id(b)
	b.S[0] = 5
	return mem.First(x)
}

func Callee() int {
	s := []int{1}
	mem.Set(mem.Box{S: s})
	return s[0]
}

func Two() int {
	x, y := mem.Pair(mem.Box{S: []int{1}})
	c, _ := x.(mem.Box)
	if len(c.S) > 0 {
		c.S[0] = 7
	}
	return mem.First(y)
}
