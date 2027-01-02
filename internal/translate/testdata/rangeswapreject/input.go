// Package rangeswapreject writes the memory of a range loop after a swap in the body gives it
// another place. Go reads the elements from that memory at each pass, and the model from a copy
// before the loop (issue #2018).
package rangeswapreject

import "slices"

type U struct{ b []int }

type N struct{ v int }

type T struct {
	a, c, d []int
	r, q    [][]int
	m, n    map[int]int
	ps, pq  []*N
	u, w    U
}

func set(b []int, y int) { b[1] = y }

// Swap: the loop goes on with the memory that is t.a now.
func Swap(t, o *T, y int) int {
	s := 0
	for i, v := range t.r[0] {
		if i == 0 {
			t.a, t.r[0] = t.r[0], t.a
			t.a[1] = y
		}
		s += v
	}
	return s
}

// Call writes it in a call.
func Call(t, o *T, y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			t.a, t.c = t.c, t.a
			set(t.c, y)
		}
		s += v
	}
	return s
}

// Two: the memory moves two times.
func Two(t, o *T, y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			t.a, t.c = t.c, t.a
			t.c, t.d = t.d, t.c
			t.d[1] = y
		}
		s += v
	}
	return s
}

// Three moves three slices.
func Three(t, o *T, y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			t.a, t.c, t.d = t.c, t.d, t.a
			t.d[1] = y
		}
		s += v
	}
	return s
}

// Outer moves the slice that holds the one of the loop.
func Outer(t, o *T, y int) int {
	s := 0
	for i, v := range t.r[0] {
		if i == 0 {
			t.r, t.q = t.q, t.r
			t.q[0][1] = y
		}
		s += v
	}
	return s
}

// Field moves the struct that holds it.
func Field(t, o *T, y int) int {
	s := 0
	for i, v := range t.u.b {
		if i == 0 {
			t.u, t.w = t.w, t.u
			t.w.b[1] = y
		}
		s += v
	}
	return s
}

// Whole moves all of the two structs.
func Whole(t, o *T, y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			*t, *o = *o, *t
			o.a[1] = y
		}
		s += v
	}
	return s
}

// Other moves it to another struct.
func Other(t, o *T, y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			o.c, t.a = t.a, o.c
			o.c[1] = y
		}
		s += v
	}
	return s
}

// Later writes in a pass after the one of the swap.
func Later(t, o *T, y int) int {
	s := 0
	for i, v := range t.a {
		if i == 1 {
			t.c[2] = y
		}
		if i == 0 {
			t.a, t.c = t.c, t.a
		}
		s += v
	}
	return s
}

// Map: a map has the same rule.
func Map(t, o *T, y int) int {
	s := 0
	for k, v := range t.m {
		t.m, t.n = t.n, t.m
		t.n[k+1] = y
		s += v
	}
	return s
}

// Seq is a loop over slices.All.
func Seq(t, o *T, y int) int {
	s := 0
	for i, v := range slices.All(t.a) {
		if i == 0 {
			t.a, t.c = t.c, t.a
			t.c[1] = y
		}
		s += v
	}
	return s
}

// Pointers writes an element, and not through the pointer.
func Pointers(t *T, y int) int {
	s := 0
	for i, p := range t.ps {
		if i == 0 {
			t.ps, t.pq = t.pq, t.ps
			t.pq[1] = &N{y}
		}
		s += p.v
	}
	return s
}

// Lit is a loop in a function literal.
func Lit(t *T, y int) int {
	f := func() int {
		s := 0
		for i, v := range t.a {
			if i == 0 {
				t.a, t.c = t.c, t.a
				t.c[1] = y
			}
			s += v
		}
		return s
	}
	return f()
}
