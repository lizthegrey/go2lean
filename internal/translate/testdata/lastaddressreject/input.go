// Package lastaddressreject takes the address of a variable that has another use (#1566).
package lastaddressreject

type S struct {
	p, q *int
}

type V struct{ s []int }

type H struct{ v *V }

// After writes the variable after the statement.
func After(s *S, n int) int {
	s.p = &n
	n = 2
	return *s.p
}

// Two gives two names to n.
func Two(s *S, n int) {
	s.p, s.q = &n, &n
}

// Loop has one variable in all passes.
func Loop(s *S, xs []int) {
	n := 0
	for _, x := range xs {
		n += x
		s.p = &n
	}
}

// Holds stores a slice of the caller: the new memory is only that of v.
func Holds(h *H, s []int) {
	v := V{s: s}
	h.v = &v
	h.v.s[0] = 1
}
