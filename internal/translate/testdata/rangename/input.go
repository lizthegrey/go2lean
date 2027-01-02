// Package rangename has range loops whose body writes memory that the loop does not read any more, or
// never reads (issue #2027).
package rangename

type L struct {
	xs   []int
	next *L
}

type E struct{ v int }

type T struct {
	a, c []int
	r    [][]int
	m    map[int][]int
	l    *L
	p    *T
	es   []E
}

// A has an array, which is not the memory of its slice.
type A struct {
	a, c []int
	n    int
	h    [2]int
}

func (t *A) push(y int) { t.c = append(t.c, y) }

func (t *A) inc() { t.n++; t.h[1] = t.n }

// Array calls methods that write the array and the fields.
func (t *A) Array() int {
	s := 0
	for _, v := range t.a {
		t.push(v)
		t.inc()
		s += v
	}
	return s + t.h[1]
}

func (t *T) add(y int) { t.a = append(t.a, y) }

func (t *T) addc(y int) { t.c = append(t.c, y) }

// This writes the element of this pass, also in its new place.
func (t *T) This(y int) int {
	s := 0
	for i, v := range t.a {
		t.a, t.c = t.c, t.a
		t.c[i] = y
		s += v
	}
	return s
}

// Next writes the slice of another node.
func (t *T) Next(y int) int {
	s := 0
	for i, v := range t.l.xs {
		t.l.next.xs[i] = v + y
		s += v
	}
	return s
}

// Add writes past the slice of the loop.
func (t *T) Add(y int) int {
	s := 0
	for i, v := range t.a {
		t.add(y)
		s += v + i
	}
	return s
}

// AddSwap does that in its new place.
func (t *T) AddSwap(y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			t.a, t.c = t.c, t.a
			t.addc(y)
		}
		s += v
	}
	return s
}

// New gives the field new memory, and writes that.
func (t *T) New(y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			t.a = []int{1, 2}
			t.c[0] = y
		}
		s += v
	}
	return s
}
