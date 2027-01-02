// Package callorder has two or more calls that write in one assignment or return. Go makes the
// calls from left to right (issue #1566).
package callorder

type It struct{ N, I int }

//lean:may_panic
func (t *It) Next() bool {
	if t.I < t.N && t.I < 20 && t.I > -5 {
		t.I++
		return true
	}
	return false
}

//lean:may_panic
func (t *It) Pop() int {
	t.I = t.I*2 + 3
	return t.I
}

//lean:may_panic
func take(xs []int, n int) int {
	if n >= 0 && n < len(xs) {
		xs[n] = xs[n]%50*2 + 1
		return xs[n]
	}
	return -1
}

//lean:may_panic
func bump(p *int) int {
	*p = *p*2 + 1
	return *p
}

//lean:heap
type N struct {
	next *N
	id   int
}

type G struct {
	nodes map[int]*N
	n     int
}

//lean:may_panic
func (g *G) Add(id int) *N {
	if n, ok := g.nodes[id]; ok {
		return n
	}
	g.n++
	n := &N{id: id*100 + g.n}
	g.nodes[id] = n
	return n
}

var cnt int

//lean:may_panic
func mk(v int) *N {
	cnt++
	return &N{id: v*10 + cnt}
}

//lean:may_panic
func Graph(a, b int8) (int, int, int, int) {
	g := &G{nodes: map[int]*N{}}
	x, y := g.Add(int(a)%3), g.Add(int(b)%3)
	z, w := g.Add(int(b)%3), g.Add(1)
	return x.id, y.id, z.id, w.id + g.n*1000
}

//lean:may_panic
func Return(n, i int8) (int, int, bool) {
	t := &It{int(n), int(i) % 4}
	if i > 50 {
		return t.Pop(), t.Pop(), t.Next()
	}
	return t.Pop(), 7, t.Next()
}

//lean:may_panic
func Value(n, i int8) (int, int, int) {
	t := It{int(n), int(i) % 4}
	a, b := t.Pop(), t.Pop()
	_, c := t.Next(), t.Pop()
	return a, b, c
}

//lean:may_panic
func Elements(xs []int, k int8) (int, int, int) {
	a, b := take(xs, int(k)%4), take(xs, int(k)%4+1)
	b, c := take(xs, b), take(xs, a-b)
	return a, b, c
}

//lean:may_panic
func Address(k int8) (int, int, int) {
	x := int(k)
	a, b := bump(&x), bump(&x)
	return a, b, x
}

//lean:may_panic
func Assign(n, i int8) (int, int) {
	t := &It{int(n), int(i) % 4}
	a, b := 1, 2
	a, b = t.Pop(), t.Pop()
	b, a = t.Pop(), t.Pop()
	return a, b
}

//lean:may_panic
func Arguments(xs []int) (int, int) {
	a, b := 0, 1
	a, b = take(xs, b), take(xs, a)
	return a, b
}

//lean:may_panic
func Nodes(k int8) (int, int) {
	cnt = 0
	a, b := &N{}, &N{}
	a.next, b.next = mk(int(k)), mk(2)
	a, b = b.next, a.next
	return a.id, b.id
}

//lean:may_panic
func Named(n int8) (a int, ok bool) {
	t := &It{N: int(n)}
	a, ok = t.Pop(), t.Next()
	if ok {
		return t.Pop(), t.Next()
	}
	return
}

// Nil panics in the first call or in the second one.
//
//lean:may_panic
func Nil(k uint8) (int, int) {
	t, u := &It{}, &It{N: 1}
	if k%4 == 0 {
		t = nil
	}
	if k%4 == 1 {
		u = nil
	}
	a, b := t.Pop(), u.Pop()
	return a, b
}

//lean:may_panic
func (n *N) Push(v int) *N {
	n.next = mk(v)
	n.next.id += n.id
	return n.next
}

// Methods calls methods of two nodes, or of one node twice, and writes the nodes.
//
//lean:may_panic
func Methods(k int8, same bool) (int, int, int, int) {
	cnt = int(k)
	a := mk(3)
	b := a
	if !same {
		b = mk(5)
	}
	a.next, b.next = b.Push(1), a.Push(int(k))
	p, q := a.next, b.next
	a, b = b.Push(7), a.Push(9)
	p, q = p.Push(2), q.Push(4)
	return p.id, q.id, a.id, b.id
}
