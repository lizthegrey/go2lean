// Package rangeswap has a swap in or beside a range loop that changes nothing for the loop
// (issue #2018).
package rangeswap

type U struct{ b, e []int }

type T struct {
	a, c, d []int
	r, q    [][]int
	u, w    U
}

// NoWrite: nothing writes the memory of the loop.
func NoWrite(t *T) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			t.a, t.c = t.c, t.a
		}
		s += v
	}
	return s
}

// Unrelated swaps two other slices.
func Unrelated(t *T, y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			t.c, t.d = t.d, t.c
			t.c[0] = y
		}
		s += v
	}
	return s
}

// Index reads the elements itself.
func Index(t *T, y int) int {
	s := 0
	for i := range t.a {
		if i == 0 {
			t.a, t.c = t.c, t.a
			t.c[1] = y
		}
		s += t.c[i]
	}
	return s
}

// Steps swaps after the loop.
func Steps(t *T, y int) int {
	for range 2 {
		for i, v := range t.a {
			t.c[i] = v + y
		}
		t.a, t.c = t.c, t.a
	}
	return t.a[0]
}

// Root swaps the slices of another struct.
func Root(t *T, y int) int {
	o := &T{a: []int{1}, c: []int{2}}
	s := 0
	for i, v := range t.a {
		if i == 0 {
			o.a, o.c = o.c, o.a
			o.c[0] = y
		}
		s += v
	}
	return s + o.a[0]
}

// Replace gives the element another slice, and the loop goes on with the old one.
func Replace(t *T, y int) int {
	s := 0
	for i, v := range t.r[0] {
		if i == 0 {
			t.r, t.q = t.q, t.r
			t.q[0] = []int{y}
		}
		s += v
	}
	return s
}

// Beside writes the other field of the struct.
func Beside(t *T, y int) int {
	s := 0
	for i, v := range t.u.b {
		if i == 0 {
			t.u, t.w = t.w, t.u
			t.w.e[0] = y
		}
		s += v
	}
	return s
}
