// Package heapinoutreject gives the address of a field of a node to a function that
// also reaches the field in another way: the function of the model has a copy (issue
// #1086).
package heapinoutreject

type C struct{ v, w int }

//lean:heap
type P struct {
	n, k int
	c    C
	next *P
	xs   []int
	a    [3]int
}

var g int

func read(x *int, q *P) int { *x = 9; return q.n }

func write(x *int, q *P) int { *x += 1; q.n = 40; return *x }

func deep(x *int, q *P) int { *x = 9; return read2(q) }

func read2(q *P) int { return q.n }

func whole(x *int, q *P) { *x = 9; *q = P{} }

func two(x, y *int) int { *x = 9; return *y }

func (c *C) part(q *P) { c.v = 1; q.c.w = 7 }

func move(c *C, q *P) { c.v = 5; q.next = &P{} }

func key(x *int, q *P) { *x = 5; q.k = 1 }

func state(x *int) { *x = 5; g = 1 }

func (c *C) eq(d *C) bool { c.v = 1; return d.v == 1 }

//lean:trusted
//lean:ensures true
func trusted(x *int, q *P) int { *x = 9; return 1 }

type box struct{ q *P }

func (b *box) in(x *int) int { *x = 9; return b.q.n }

//lean:ensures true
func Read(p *P) int { x := read(&p.n, p); return x }

//lean:ensures true
func Write(p *P) int { x := write(&p.n, p); return x }

//lean:ensures true
func Deep(p *P) int { x := deep(&p.n, p); return x }

//lean:ensures true
func Whole(p *P) { whole(&p.n, p) }

//lean:ensures true
func Two(p, q *P) int { x := two(&p.n, &q.n); return x }

//lean:ensures true
func Part(p *P) { p.c.part(p) }

//lean:ensures true
func Paren(p *P) { ((*p).c).part(p) }

//lean:ensures true
func Path(p *P) { move(&p.next.c, p) }

//lean:ensures true
func Index(p *P) { key(&p.xs[p.k], p) }

//lean:ensures true
func State(p *P) { state(&p.xs[g]) }

//lean:ensures true
func Local() int { a := []int{0, 0}; state(&a[g]); return a[0] }

//lean:ensures true
func Method(p, q *P) bool { x := p.c.eq(&q.c); return x }

//lean:ensures true
func Trusted(p *P) int { x := trusted(&p.n, p); return x }

//lean:ensures true
func Box(p *P) int { b := box{q: p}; x := b.in(&p.n); return x }

func many(x *int, ys ...*int) int { *x = 9; return *ys[len(ys)-1] }

//lean:ensures true
func Variadic(p, q *P) int { x := many(&p.n, &p.k, &q.n); return x }

type W[T any] struct{ v T }

func (w W[T]) state(x *int) { *x = 5; g = 1 }

//lean:ensures true
func Generic() int { a := []int{0, 0}; w := W[int]{}; w.state(&a[g]); return a[0] }

func (c *C) get(d *C) int { d.v = 1; return c.v }

// Receiver writes the argument and reads the receiver.
//
//lean:ensures true
func Receiver(p, q *P) int { x := p.c.get(&q.c); return x }

// The functions below only read the place, and write it in another way.

func r1(x *int, q *P) int { q.n = 40; return *x }

//lean:ensures true
func ReadOnly(p *P) int { x := r1(&p.n, p); return x }

func (c *C) rd(q *P) int { q.c.v = 40; return c.v }

//lean:ensures true
func ReadRecv(p *P) int { x := p.c.rd(p); return x }

//lean:ensures true
func ReadReturn(p *P) int { return p.c.rd(p) }

func r2(x *int, q *P) int { q.next.n = 40; return *x }

//lean:ensures true
func ReadPath(p, z *P) int { x := r2(&p.n, z); return x }

var h *P

func r3(x *int) int { h.n = 40; return *x }

//lean:ensures true
func ReadVar(p *P) int { h = p; x := r3(&p.n); return x }

func r4(x *int, q *P) int { inc(&q.n); return *x }

func inc(x *int) { *x = 40 }

//lean:ensures true
func ReadDeep(p *P) int { x := r4(&p.n, p); return x }

func r5[T any](x *T, q *P) T { q.n = 40; return *x }

//lean:ensures true
func ReadGeneric(p *P) int { x := r5(&p.n, p); return x }

func r6(x *int, q *P) int { q.a[1] = 40; return *x }

//lean:ensures true
func ReadArray(p *P) int { x := r6(&p.a[1], p); return x }

func r7(x *int, q *P) int { q.xs[1] = 40; return *x }

//lean:ensures true
func ReadElement(p *P) int { x := r7(&p.xs[1], p); return x }

func r8(x []int, q *P) int { q.a[0] = 40; return x[0] }

//lean:ensures true
func ReadPart(p *P) int { x := r8(p.a[:], p); return x }

//lean:trusted
//lean:ensures true
func r9(x *int, q *P) int { q.n = 40; return *x }

//lean:ensures true
func ReadTrusted(p *P) int { x := r9(&p.n, p); return x }

func r10(x []int, q *P) int { copy(q.a[:], []int{40}); return x[0] }

//lean:ensures true
func ReadCopy(p *P) int { x := r10(p.a[:], p); return x }

func r11(q *P, xs ...*int) int { q.n = 40; return *xs[1] }

//lean:ensures true
func ReadVariadic(p *P) int { x := r11(p, &p.k, &p.n); return x }
