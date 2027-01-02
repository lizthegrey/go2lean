// Package rangenamereject writes the memory that a range loop goes over, after its old place lets
// it go. The loop is one more name for that memory until it ends (issue #2027).
package rangenamereject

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

func set(b []int, y int) { b[1] = y }

func (t *T) swap() { t.a, t.c = t.c, t.a }

func (t *T) step() { t.l = t.l.next }

func (e *E) put(y int) { e.v = y }

// Take: x has the slice that t.a had.
func (t *T) Take(y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			x := t.a
			t.a = nil
			x[1] = y
		}
		s += v
	}
	return s
}

// TakeCall writes it in a call.
func (t *T) TakeCall(y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			x := t.a
			t.a = []int{0}
			set(x, y)
		}
		s += v
	}
	return s
}

// Outer takes the slice that has the one of the loop.
func (t *T) Outer(y int) int {
	s := 0
	for i, v := range t.r[0] {
		if i == 0 {
			x := t.r
			t.r = nil
			x[0][1] = y
		}
		s += v
	}
	return s
}

// Map takes a map that has it.
func (t *T) Map(y int) int {
	s := 0
	for i, v := range t.m[1] {
		if i == 0 {
			x := t.m
			t.m = nil
			x[1][1] = y
		}
		s += v
	}
	return s
}

// List drops the first node.
func (t *T) List(y int) int {
	s := 0
	for i, v := range t.l.next.xs {
		if i == 0 {
			t.l = t.l.next
			t.l.xs[1] = y
		}
		s += v
	}
	return s
}

// ListIn drops a node in the list.
func (t *T) ListIn(y int) int {
	s := 0
	for i, v := range t.l.next.next.xs {
		if i == 0 {
			t.l.next = t.l.next.next
			t.l.next.xs[1] = y
		}
		s += v
	}
	return s
}

// ListPush adds a node before it.
func (t *T) ListPush(y int) int {
	s := 0
	for i, v := range t.l.xs {
		if i == 0 {
			t.l = &L{nil, t.l}
			t.l.next.xs[1] = y
		}
		s += v
	}
	return s
}

// ListStep drops the node in a method.
func (t *T) ListStep(y int) int {
	s := 0
	for i, v := range t.l.next.xs {
		if i == 0 {
			t.step()
			t.l.xs[1] = y
		}
		s += v
	}
	return s
}

// Pointer takes the struct that has it.
func (t *T) Pointer(y int) int {
	s := 0
	for i, v := range t.p.a {
		if i == 0 {
			q := t.p
			t.p = nil
			q.a[1] = y
		}
		s += v
	}
	return s
}

// SwapCall swaps in a method.
func (t *T) SwapCall(y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			t.swap()
			t.c[1] = y
		}
		s += v
	}
	return s
}

// SwapLit swaps in a function literal.
func (t *T) SwapLit(y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			f := func() { t.a, t.c = t.c, t.a }
			f()
			t.c[1] = y
		}
		s += v
	}
	return s
}

// Elem writes a field of an element.
func (t *T) Elem(y int) int {
	s := 0
	for i, v := range t.es {
		if i == 0 {
			x := t.es
			t.es = nil
			x[1].v = y
		}
		s += v.v
	}
	return s
}

// ElemCall writes it in a method of the element.
func (t *T) ElemCall(y int) int {
	s := 0
	for i, v := range t.es {
		if i == 0 {
			x := t.es
			t.es = nil
			x[1].put(y)
		}
		s += v.v
	}
	return s
}
