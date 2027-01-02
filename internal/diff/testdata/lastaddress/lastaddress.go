// Package lastaddress has functions that take the address of a variable that nothing uses
// again (#1566). A write through the pointer after that must be seen through it, and
// nowhere else.
package lastaddress

type Level int

type Opts struct {
	level *Level
	n     int
}

func (o *Opts) set(l Level) { o.level = &l }

// Set writes through the stored pointer and reads the argument.
func Set(l Level, d int) int {
	var o Opts
	o.set(l)
	*o.level += Level(d)
	return int(*o.level)*3 + int(l)
}

// Twice stores two addresses, one after the other.
func Twice(a, b Level) int {
	var o Opts
	o.set(a)
	x := *o.level
	o.set(b)
	return int(x)*5 + int(*o.level)
}

type Version struct {
	major int
	pre   []int
}

func parse(n int, s []int) (Version, bool) {
	pre := make([]int, len(s))
	copy(pre, s)
	return Version{major: n, pre: pre}, n > 0
}

func makeVersion(n int, s []int) (*Version, bool) {
	v, ok := parse(n, s)
	vp := &v
	return vp, ok
}

// New writes the memory that the variable holds.
func New(n int, s []int) int {
	v, ok := makeVersion(n, s)
	if len(v.pre) > 0 {
		v.pre[0] += 7
	}
	v.major++
	t := v.major
	for _, x := range v.pre {
		t = t*3 + x
	}
	for _, x := range s {
		t = t*3 + x
	}
	if ok {
		return t
	}
	return -t
}

type Stamp struct{ at *int }

func newStamp(at int) *Stamp { return &Stamp{at: &at} }

func (s *Stamp) fill(at int) {
	if s.at == nil {
		at++
		s.at = &at
	}
}

// Fill stores the address in one branch.
func Fill(a, b int, empty bool) int {
	s := newStamp(a)
	if empty {
		s.at = nil
	}
	s.fill(b)
	*s.at *= 2
	return *s.at + a - b
}

// Each has a variable for each element.
func Each(xs []int) int {
	n := 0
	for i, x := range xs {
		y := x + i
		p := &y
		*p += 2
		n = n*3 + *p
	}
	return n
}

// Order has another value in the statement, and a panic if i is not in xs.
func Order(xs []int, i, n int) int {
	n++
	s, x := Stamp{at: &n}, xs[i]
	*s.at += x
	return *s.at
}

// Array has an array in the variable.
func Array(a [3]int, i int) int {
	b := a
	p := &b
	p[1] += i
	return p[0] + 2*p[1] + 3*a[1]
}
