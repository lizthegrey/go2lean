// Package appendnew has appends to a new slice in expressions (#1566).
package appendnew

import "strings"

type U struct {
	s []int
	n int
}

type P struct{ X, Y int }

type Ints []int

func Copy(d []int) []int                  { return append([]int{}, d...) }
func CopyNil(d []int) []int               { return append([]int(nil), d...) }
func First(n string, d []string) []string { return append([]string{n}, d...) }
func Join(n string, d []string) string    { return strings.Join(append([]string{n}, d...), ",") }
func Bytes(s string, b []byte) ([]byte, []byte) {
	return append([]byte{'x'}, s...), append([]byte("yz"), b...)
}
func Named(d []int) Ints         { return append(Ints{1}, d...) }
func Structs(p P, d []P) []P     { return append([]P{p, {X: 1}}, d...) }
func Made(n int8, d []int) []int { return append(make([]int, n), d...) }
func Room(d []int) []int         { return append(make([]int, 1, 4), d...) }
func Values(x, y int) []int      { return append([]int{x}, y, x+y, 3) }
func Conv(x int8) []int64        { return append([]int64{1}, int64(x), 2) }

// Writes changes the copy, and then the slice that was copied.
func Writes(d []int) (int, int, int) {
	c := append([]int{}, d...)
	if len(c) == 0 {
		return 0, 0, 0
	}
	c[0] = 100
	e := append([]int{5}, d...)
	d[0] = 7
	return c[0], d[0], e[1]
}

// Field puts the copy in structs.
func Field(d []int, u *U) (int, int) {
	v := &U{s: append([]int{}, d...), n: len(append([]int{1}, d...))}
	u.s = append([]int{9}, d...)
	u.s[0]++
	v.s = append(v.s, 4)
	if len(d) > 0 {
		d[0] = -1
	}
	return len(v.s)*100 + v.s[0], u.s[0]*100 + u.s[len(u.s)-1]
}

func Range(d []int) int {
	s := 0
	for i, x := range append([]int{1, 2}, d...) {
		s = s*3 + x*i
		if len(d) > 0 {
			d[0]++
		}
	}
	return s
}

// Cond appends in one side of an operator.
func Cond(d []int, i int) bool {
	return i >= 0 && i < len(d) && append([]int{}, d...)[i] > 2 || len(append([]int{1}, d...)) == 3
}

func next(p *int) int { *p++; return *p }

// Order calls functions in the values.
func Order(x int) []int {
	a := next(&x)
	c := append([]int{a}, x, x*2)
	return append([]int{len(c)}, c...)
}

// Panics reads out of range in a value.
func Panics(d []int, i int) []int { return append([]int{1}, d[i], 2) }

// Loop copies in each pass.
func Loop(d []int, n int8) int {
	s := 0
	for i := range n {
		c := append([]int{int(i)}, d...)
		c[0] += len(c)
		s += c[0]
	}
	return s
}

// Callers uses functions that give a copy.
func Callers(d []int) (int, int) {
	a, b := Copy(d), CopyNil(d)
	if len(a) > 0 {
		a[0], b[0] = 50, 60
	}
	t := 0
	for _, x := range d {
		t += x
	}
	return t, len(a) + len(b)
}

// CallField calls Field and next.
func CallField(d []int) (int, int, int) {
	u := &U{}
	a, b := Field(d, u)
	return a, b, len(u.s)
}

// Nil compares the copies with nil: a copy with a literal is never nil.
func Nil(d []int) (bool, bool) {
	a := append([]int(nil), d...)
	b := append([]int{}, d...)
	return a == nil, b == nil
}
