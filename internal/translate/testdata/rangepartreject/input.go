// Package rangepartreject writes the elements of the part of a slice that a range is over,
// or ranges over a part of an array (#1566).
package rangepartreject

import "slices"

type N struct{ k int }

type T struct{ xs []int }

func set(s []int, x int) { s[0] = x }

// Shift writes the element of the last pass, by its index in the slice.
func Shift(s []int) {
	for i, x := range s[1:] {
		s[i] = x
	}
}

func Next(s []int) {
	for i, x := range s[1:3] {
		s[i+2] = x
	}
}

func Field(t *T) {
	for i, x := range t.xs[1:] {
		t.xs[i] = x
	}
}

func Call(s []int) {
	for _, x := range s[1:] {
		set(s, x)
	}
}

func Copy(s []int) (n int) {
	for _, x := range s[1:] {
		copy(s[2:], s)
		n += x
	}
	return n
}

func Name(s []int) {
	q := s[1:]
	for i, x := range s[1:] {
		q[(i+1)%len(q)] = x
	}
}

func Append(s []int) (n int) {
	for _, x := range s[1:] {
		s = append(s[:2], x)
	}
	return n
}

// Value writes through the value of the loop.
func Value(s []*N) {
	for _, p := range s[1:] {
		p.k = 3
	}
}

// Literal has the loop in a function literal.
func Literal(s []int) {
	f := func(q []int) {
		for i, x := range q[1:] {
			q[i] = x
		}
	}
	f(s)
}

// Array has the elements in the array itself.
func Array(a [4]int) (n int) {
	for i, x := range a[1:] {
		a[i] = x
		n += a[2]
	}
	return n
}

// Max has a third bound.
func Max(s []int) []int {
	var out []int
	for _, x := range s[1:2:3] {
		out = append(out, x)
	}
	return out
}

// Iterator gives the rows with one variable, and a write of a row is a write of s.
func Iterator(s [][]int) int {
	for r := range slices.Values(s) {
		r[0] = 5
	}
	return s[0][0]
}

// Held keeps a row that an iterator gives.
func Held(s [][]int) int {
	var last []int
	for r := range slices.Values(s) {
		last = r
	}
	s[0][0] = 5
	return last[0]
}

type K struct{ n *N }

// Keys gives the keys of a map with one variable.
func Keys(n *N) int {
	m := map[K]int{{n}: 1}
	var last K
	for k := range m {
		last = k
	}
	n.k = 5
	return last.n.k
}
