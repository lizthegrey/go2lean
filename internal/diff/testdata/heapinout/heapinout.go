// Package heapinout gives the address of a field of a node to a function that does
// not reach the field in another way (issue #1086).
package heapinout

type C struct{ v, w int }

//lean:heap
type P struct {
	n, k int
	c    C
	next *P
	xs   []int
}

//lean:heap
type Q struct{ n int }

var g int

//lean:ensures *x == 9
func set(x *int) { *x = 9 }

func other(x *int, q *P) int { *x = 9; q.k = 4; return q.k }

func copied(x *int, n int) int { *x = 9; return n }

func node(x *int, q *Q) int { *x = 9; q.n = 5; return q.n }

func (c *C) hit(q *P) int { c.v += 2; return q.n }

func reads(x *int) int { *x = 9; return g }

func Set() int { p := &P{n: 1}; set(&p.n); return p.n }

func Other() (int, int, int) { p := &P{n: 1}; x := other(&p.n, p); return x, p.n, p.k }

func Copied() (int, int) { p := &P{n: 1}; x := copied(&p.n, p.n); return x, p.n }

// Node has a field of another type with the same name.
func Node() (int, int) { p, q := &P{n: 1}, &Q{n: 2}; x := node(&p.n, q); return x, p.n }

func Method() (int, int) { p := &P{n: 1}; x := p.c.hit(p); return x, p.c.v }

func swap(x, y *int) { *x, *y = *y, *x }

func Two() (int, int) { p := &P{n: 1, k: 2}; swap(&p.n, &p.k); return p.n, p.k }

func Index() (int, int) { g = 1; a := []int{1, 2}; x := reads(&a[g]); return x, a[1] }

func rest(x *int, ys ...int) int { *x = 9; return len(ys) }

// Variadic copies p.n into a slice of the call.
func Variadic() (int, int) { p := &P{n: 1}; x := rest(&p.n, p.n, p.n); return x, p.n }

func get(x *int, q *P) int { q.k = 4; return *x }

// Reads writes another field than the one that it reads.
func Reads() int { p := &P{n: 1}; x := get(&p.n, p); return x }

// Moved writes the path to the place, which does not change the address.
func Moved() int { p := &P{next: &P{n: 1}}; x := move(&p.next.n, p); return x }

func move(x *int, q *P) int { q.next = nil; return *x }
