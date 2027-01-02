package condcalls

//lean:may_panic
func TwoNames(n int8) (int, int) {
	t := &It{N: int(n)}
	u := t
	c := 0
	//lean:decreases 100 - c
	for c < 9 && t.Next() {
		c++
	}
	return u.I, c
}

//lean:may_panic
func Swap(n, m int8) (int, int) {
	t := &It{N: int(n)}
	u := &It{N: int(m)}
	c := 0
	//lean:decreases 100 - c
	for c < 9 && t.Next() {
		c++
		if c == 3 {
			t, u = u, t
		}
	}
	return u.I, t.I
}

//lean:may_panic
func Elements(n, m int8, b bool) int {
	ts := []It{{N: int(n)}, {N: int(m)}}
	c := 0
	for i := range ts {
		//lean:decreases 100 - c
		for c < 90 && ts[i].Next() {
			c++
		}
		p := &ts[i]
		if b && p.Next() || p.I > 3 {
			c += 5
		}
	}
	return c*100 + ts[0].I + ts[1].I
}

//lean:may_panic
func Copies(n, i int8, b bool) (int, bool) {
	t := It{N: int(n), I: int(i)}
	u := t
	ok := t.I > 2 && t.Next() || b && u.Next()
	return t.I*100 + u.I, ok
}

//lean:may_panic
func Reads(n, i int8) int {
	t := &It{N: int(n), I: int(i) % 4}
	if t.I == 1 && t.Next() && t.I == 2 && t.Next() {
		return t.I
	}
	if t.I == 2 || t.Next() && t.I != 3 {
		return 100 + t.I
	}
	return -t.I
}

//lean:may_panic
func Shadow(n, i int8) int {
	t := &It{N: int(n), I: int(i) % 4}
	cond := 4
	done := t.I == 1 || t.Next()
	if cond == 4 && t.Next() {
		cond++
	}
	if x := t.I; x > 2 || t.Next() {
		x := 9
		cond += x
	}
	if done {
		cond += 100
	}
	return cond*100 + t.I
}

//lean:may_panic
func InRange(n int8, xs []int) int {
	t := &It{N: int(n)}
	s := 0
	for _, x := range xs {
		if x > 2 && t.Next() {
			s += x % 10
		} else if x < 0 || !t.Next() {
			s--
			continue
		}
		if s > 15 && t.Next() {
			break
		}
	}
	return s*100 + t.I
}

//lean:may_panic
func Nil(b, c bool) int {
	var t *It
	if b && c && t.Next() {
		return 1
	}
	if c || t.Next() {
		return 2
	}
	return 3
}

//lean:may_panic
func bump(p *int) bool {
	*p += 2
	return *p < 9
}

//lean:may_panic
func Address(x int8) int {
	y := int(x)
	if bump(&y) && y > 3 {
		return y * 10
	}
	//lean:decreases 9 - y
	for bump(&y) && y > -40 {
	}
	return y
}

//lean:may_panic
func Literal(n, i int8) int {
	t := &It{N: int(n), I: int(i) % 4}
	c := 0
	f := func() bool { return c < 3 && t.Next() }
	if f() {
		c += 10
	}
	if f() {
		c += 5
	}
	return c*100 + t.I
}

// Copy has copy in the two places.
//
//lean:may_panic
func Copy(xs, ys []int, b bool) int {
	a := make([]int, 3)
	n := 0
	//lean:decreases 5 - n
	for n < 4 && copy(a, xs) > 1 {
		n++
		a[0]++
	}
	if b && copy(a[1:], ys) > 0 {
		n += 10
	}
	return n*1000 + a[0]%10*100 + a[1]%10*10 + a[2]%10
}

var total int

//lean:may_panic
func (t *It) Add() bool {
	t.I++
	total += 2
	return t.I%3 != 0
}

// Global reads the package-level variable that the call writes.
//
//lean:may_panic
func Global(i, k int8) (int, int) {
	total = int(k) % 5
	t := &It{I: int(i) % 7}
	r := 0
	if (t.Add() && total > 3) || total == 2 {
		r = 1
	}
	//lean:decreases 30 - total
	for t.Add() && total < 20 || total == 6 {
		r += 10
	}
	return r + t.I*100, total
}

// Pointer reads a variable that the call writes through a pointer.
//
//lean:may_panic
func Pointer(x int8) int {
	y := int(x)
	p := &y
	if bump(p) && y > 3 {
		return y * 10
	}
	if ok := bump(p) && y%2 == 0 || y > 5; ok {
		return y
	}
	return -y
}

// Init has the condition in the statement before an if and a switch.
//
//lean:may_panic
func Init(n, i int8, b bool) (int, int) {
	t := &It{N: int(n), I: int(i) % 9}
	ok := 1
	if ok := b && t.Next(); !ok {
		return 1, t.I
	} else if k := t.I > 2 || t.Next(); k && ok {
		t.I++
	}
	switch k := t.I > 5 && t.Next(); {
	case k:
		ok += 4
	}
	return ok, t.I
}
