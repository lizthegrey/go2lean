// Package anyfieldreject compares structs with an any in them, and writes memory that an
// any in a field has (issue #1618).
package anyfieldreject

import "fmt"

type Box struct{ S []int }

type H struct{ X any }

type HP struct{ P *H }

var N int

type Bad int

func (b Bad) String() string { N++; return "" }

func Eq(a, b H) bool { return a == b }

func EqP(a, b [2]H) bool { return a == b }

func Key(m map[H]int, h H) int { return m[h] }

func Share() int {
	b := Box{[]int{1}}
	h := H{b}
	b.S[0] = 5
	c := h.X.(Box)
	return c.S[0]
}

func Write() int {
	h := H{Box{[]int{1}}}
	g := h
	c := h.X.(Box)
	c.S[0] = 7
	return g.X.(Box).S[0]
}

func Param(h H) {
	if c, ok := h.X.(Box); ok && len(c.S) > 0 {
		c.S[0] = 7
	}
}

func Sl(s []int) int {
	h := H{Box{s}}
	s[0] = 3
	return h.X.(Box).S[0]
}

func Set(p *HP, b Box) { p.P.X = b; b.S[0] = 1 }

func InAny(a, b any) bool { return a == b }

func Gen[T comparable](a, b T) bool { return a == b }

func G(a, b H) bool { return Gen(a, b) }

func Switch(a, b H) int {
	switch a {
	case b:
		return 1
	}
	return 0
}

func SwitchField(a, b H) int {
	switch a.X {
	case b.X:
		return 1
	}
	return 0
}

type Vals []any

func Index(vs Vals, x any) bool { return vs[0] == x }

type Deep struct{ H H }

func EqDeep(a, b Deep) bool { return a == b }

type Fn struct{ F func() }

func Func(f Fn) H { return H{f} }

func Map(m map[string]int) H { return H{m} }

func Printed(h H) string { return fmt.Sprint(h) }

// The copies of a call and of a pointer share the memory too.
func Keep(h H) (H, any) { return h, h.X }

func Two() int {
	h := H{Box{[]int{1}}}
	a, b := Keep(h)
	c, _ := a.X.(Box)
	if len(c.S) > 0 {
		c.S[0] = 9
	}
	d, _ := b.(Box)
	if len(d.S) > 0 {
		return d.S[0]
	}
	return 0
}

func Ptr(b *Box) H { return H{*b} }

func Later() int {
	b := &Box{[]int{1}}
	h := Ptr(b)
	b.S[0] = 4
	c, _ := h.X.(Box)
	if len(c.S) > 0 {
		return c.S[0]
	}
	return 0
}
