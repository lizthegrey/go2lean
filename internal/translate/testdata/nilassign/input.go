// Package nilassign has nil in an assignment of two or more values.
package nilassign

// T has a field of each type that can be nil.
type T struct {
	n int
	p *int
	s []int
	m map[string]int
	f func(int) int
	e error
}

// Reset gives new values to variables of each type.
//
//lean:ensures result == 0
func Reset(n int, p *int, s []int, m map[string]int, f func(int) int, e error, a any) int {
	n, p, s = 0, nil, nil
	m, f, e, a = nil, nil, nil, nil
	if p != nil || len(s) > 0 || m != nil || f != nil || e != nil || a != nil {
		return 1
	}
	return n
}

// Fields gives new values to fields.
//
//lean:requires t != nil
//lean:ensures t.p == nil && t.n == 1
func Fields(t *T) {
	t.p, t.n = nil, 1
	t.s, t.m = nil, nil
}

// Declare has a new variable next to an old one.
//
//lean:ensures result == 2
func Declare(p *int) int {
	p, n := nil, 2
	if p != nil {
		return 0
	}
	return n
}

// Drop reads the old value before p gets nil.
//
//lean:requires p != nil
//lean:ensures result == p.n
func Drop(p *T) int {
	q := p
	n := 0
	n, q = q.n, nil
	if q != nil {
		return -1
	}
	return n
}

// Panics reads a pointer that is nil after the assignment.
//
//lean:may_panic
func Panics(p *int) int {
	n := 0
	n, p = 1, nil
	return *p + n
}

// Facts has the values of s == nil after an assignment to two variables.
//
//lean:ensures result == 3
func Facts() int {
	n := 0
	var s, u []int
	n, s = 1, nil
	if s == nil {
		n += 2
	}
	u, n = []int{1}, n
	if u == nil {
		n = 0
	}
	return n
}

// Both has a slice that is nil or empty: the comparison is an input of the model.
func Both(b bool) bool {
	n, s := 0, []int{}
	if b {
		n, s = 1, nil
	}
	return s == nil && n == 1
}
