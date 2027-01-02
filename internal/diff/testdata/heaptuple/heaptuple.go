// Package heaptuple has assignments of two or more values where a target is in a //lean:heap
// node (issue #1566). Each function makes its nodes from numbers, and gives what they hold.
package heaptuple

//lean:heap
type N struct {
	prev, next *N
	v, h       int
	xs         []int
	a          [3]int
	m          map[string]int
	s          S
	ok         bool
}

type S struct{ x, y int }

// ring makes a ring of k%6+1 nodes, with the values of k on.
//
//lean:may_panic
func ring(k int) *N {
	first := &N{v: k}
	last := first
	//lean:decreases 9 - i
	for i := 0; i < k%6; i++ {
		n := &N{v: k + i + 1, prev: last}
		last.next = n
		last = n
	}
	last.next, first.prev = first, last
	return first
}

// walk gives the values of the ring from n, in both ways.
//
//lean:may_panic
func walk(n *N) (int, int) {
	a, b := 0, 0
	p, q := n, n
	//lean:decreases 9 - i
	for i := 0; i < 8; i++ {
		a, b = a*3+p.v, b*3+q.v
		p, q = p.next, q.prev
	}
	return a, b
}

// at gives node i of the ring.
//
//lean:may_panic
func at(n *N, i int) *N {
	//lean:decreases i
	for i > 0 {
		n = n.next
		i--
	}
	return n
}

//lean:may_panic
func Remove(k, i uint8) (int, int) {
	r := ring(int(k))
	e := at(r, int(i%8))
	e.prev.next, e.next.prev = e.next, e.prev
	return walk(r)
}

//lean:may_panic
func Insert(k, i uint8) (int, int) {
	r := ring(int(k))
	e := at(r, int(i%8))
	n := &N{v: 1000}
	n.prev, n.next, e.next.prev, e.next = e, e.next, n, n
	return walk(r)
}

//lean:may_panic
func Reverse(k uint8) (int, int, int) {
	r := ring(int(k))
	r.prev.next = nil
	var prev *N
	cur, c := r, 0
	//lean:decreases 9 - c
	for cur != nil && c < 9 {
		prev, cur.next, cur.prev, cur, c = cur, prev, cur.next, cur.next, c+1
	}
	s := 0
	//lean:decreases c
	for n := prev; n != nil && c > 0; n = n.next {
		s = s*3 + n.v
		c--
	}
	return s, c, r.v
}

//lean:may_panic
func SwapValues(k, i, j uint8) (int, int) {
	r := ring(int(k))
	a, b := at(r, int(i%8)), at(r, int(j%8))
	a.v, b.v, a.h, b.h = b.v, a.v, b.v+1, a.v+2
	return walk(r)
}

// SwapNodes changes the two variables and a field of each.
//
//lean:may_panic
func SwapNodes(k, i, j uint8) (int, int) {
	r := ring(int(k))
	a, b := at(r, int(i%8)), at(r, int(j%8))
	a, b, a.v, b.h = b, a, b.v*2, a.v*3
	x, _ := walk(r)
	return x, a.v + b.h*1000
}

//lean:may_panic
func Chain(k uint8) (int, int) {
	r := ring(int(k))
	r.next.next.v, r.next, r.v = r.next.v, r.next.next, r.next.next.v
	x, _ := walk(r)
	return x, r.h
}

//lean:may_panic
func Elements(xs []int, i, j int8) (int, int, int) {
	n := &N{xs: []int{1, 2, 3, 4}, a: [3]int{5, 6, 7}, m: map[string]int{"a": 1, "b": 2}}
	n.h = int(i)
	n.xs[i], n.xs[j], n.h = n.xs[j], n.xs[i]+1, int(j)
	n.a[n.h], n.h, n.a[i] = n.h+100, n.a[0], n.a[1]
	n.m["a"], n.m["b"], n.m["c"] = n.m["b"], n.m["a"], len(xs)
	return n.xs[0]*1000 + n.xs[1]*100 + n.xs[2]*10 + n.xs[3], n.a[0]*1000000 + n.a[1]*1000 + n.a[2], n.h*1000 + n.m["a"]*100 + n.m["b"]*10 + n.m["c"]
}

//lean:may_panic
func Fields(k int8) (int, int, bool) {
	n := &N{s: S{int(k), 2}}
	o := &N{s: S{3, 4}}
	n.s, o.s.x, o.s.y = o.s, n.s.y, n.s.x
	n.s.x, n.ok, o.ok = n.s.y, n.s.x < 4, k > 3
	return n.s.x*10 + n.s.y, o.s.x*1000 + o.s.y, n.ok != o.ok
}

// Nil has a pointer that can be nil, in a target, in the pointer of a target and in a value.
//
//lean:may_panic
func Nil(k uint8) int {
	var q *N
	a := &N{v: 1}
	b := &N{v: 2, next: a}
	c := b
	if k%8 == 1 {
		c = q
	}
	if k%8 == 2 {
		b.next = q
	}
	if k%8 == 3 {
		a.next = b
	}
	c.v, b.next.v, a.h = 7, c.v+1, b.next.v
	a.next, b.v, a.v = b.next, 3, a.v+b.v
	return a.v*1000 + b.v*100 + a.h*10 + a.next.v
}

var last *N

// Global writes a variable of the package too.
//
//lean:may_panic
func Global(k uint8) (int, int) {
	r := ring(int(k))
	last = r.next
	r.v, last, last.h = 5, r, r.v
	last.next.h, last.v, last = last.v, last.next.v+1, last.next
	x, _ := walk(last)
	return x, r.next.h
}

// InSlice has the nodes in a slice that the statement changes too.
//
//lean:may_panic
func InSlice(k uint8, i int8) (int, int, int) {
	q := []*N{&N{v: 1}, &N{v: 2}, &N{v: 3}}
	j := int(i) % 4
	q[j].v, j, q[2].h = j+10, 0, q[j].v
	return q[0].v*100 + q[1].v*10 + q[2].v, j, q[2].h
}

// Index has an index that is not an int.
//
//lean:may_panic
func Index(i int8, j uint8, k uint64) (int, int) {
	n := &N{xs: []int{1, 2, 3}}
	if j%3 == 0 {
		n.a[j] = 5
	} else if j%3 == 1 {
		n.xs[i] = 5
	} else {
		n.xs[k] = 6
	}
	n.a[j%3], n.h = 7, 1
	return n.xs[0]*100 + n.xs[1]*10 + n.xs[2], n.a[0]*100 + n.a[1]*10 + n.a[2]
}

//lean:heap
type D struct {
	items map[string]*N
	n     int
	xs    []*N
}

// Fixed has values that are new.
//
//lean:may_panic
func Fixed(x, y int8) (int, int, int) {
	c := &D{n: 5}
	a := &N{v: int(x)}
	c.items, c.n, c.xs = map[string]*N{"a": a}, 0, []*N{a, &N{v: 3}}
	a, c.items["b"] = &N{v: int(y), next: a}, a
	r := c.items["a"].v*100 + c.items["b"].v*10 + c.xs[1].v
	c.items, c.n = make(map[string]*N), c.n+2
	a.xs, a.v = []int{1, 2}, 7
	return r, c.n*10 + len(c.items), a.v*100 + a.next.v + a.xs[0]
}

// Literal has the statement in a function literal.
//
//lean:may_panic
func Literal(x, y int8) int {
	a, b := &N{v: int(x)}, &N{v: int(y)}
	f := func() { a.v, b.v = b.v, a.v+1 }
	f()
	f()
	return a.v*1000 + b.v
}
