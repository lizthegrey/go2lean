// Package sharepairsok has values that share memory, or that could, and no
// write that a second name can see (issue #913): go2lean accepts them.
package sharepairsok

import "slices"

type box struct{ a, b []int }

type node struct {
	n    int
	next *node
}

// both gives one slice two times: the caller knows it.
func both() ([]int, []int) {
	s := make([]int, 1)
	return s, s
}

// split gives two parts of a slice.
func split(s []int, i int) (l, r []int) {
	return s[:i], s[i:]
}

// ReadBoth only reads.
//
//lean:ensures true
func ReadBoth() int {
	s, t := both()
	return s[0] + t[0]
}

// ReadParts only reads.
//
//lean:ensures true
func ReadParts() int {
	l, r := split([]int{1, 2, 3}, 1)
	return len(l) + r[0]
}

// OneName writes after the last use of the other name.
//
//lean:ensures true
func OneName() int {
	s, t := both()
	n := t[0]
	s[0] = 5
	return n + s[0]
}

// NewValue gives the other name a new value before the write.
//
//lean:ensures true
func NewValue() int {
	s, t := both()
	t = make([]int, 1)
	s[0] = 5
	return s[0] + t[0]
}

// Fields has a new slice in each field.
//
//lean:ensures true
func Fields() int {
	p := box{a: []int{1}, b: []int{1}}
	p.a[0] = 5
	return p.a[0] + p.b[0]
}

// List writes one node of a list of new nodes.
//
//lean:ensures true
func List() int {
	l := &node{n: 1, next: &node{n: 2}}
	l.n = 5
	return l.n + l.next.n
}

func fill(p, q *node, n int) {
	p.n = n
	q.n = n + 1
}

func pair() (*node, *node) { return &node{}, &node{} }

// Own has two results that share nothing.
//
//lean:ensures true
func Own() int {
	p, q := pair()
	fill(p, q, 3)
	return p.n + q.n
}

type stack[T any] struct{ items []T }

func (s *stack[T]) push(v T) { s.items = append(s.items, v) }

// Generic stores new values in a generic container.
//
//lean:ensures true
func Generic() int {
	s := &stack[[]int]{}
	s.push([]int{1})
	s.push([]int{2})
	s.items[0][0] = 5
	return s.items[1][0]
}

func rows(n int) [][]int {
	var out [][]int
	//lean:invariant true
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		out = append(out, make([]int, 1))
	}
	return out
}

// Rows writes one row of a table of new rows.
//
//lean:requires n > 1
//lean:ensures  true
func Rows(n int) int {
	t := rows(n)
	t[0][0] = 5
	return t[1][0]
}

func sum(ps ...*node) int {
	n := 0
	//lean:invariant true
	for _, p := range ps {
		n += p.n
	}
	return n
}

// Args gives the arguments of a ... parameter to a function that reads them.
//
//lean:ensures true
func Args() int {
	p, q := pair()
	p.n = 1
	return sum(p, q)
}

func setInts(xs ...int) int {
	xs[0] = 5
	return xs[0]
}

// Packed: Go makes a new slice for the arguments.
//
//lean:ensures true
func Packed() int {
	n := 1
	return setInts(n, 2) + n
}

func splitParts(p box) ([]int, []int) { return p.a, p.b }

// ArgParts: the two parts of the argument have memory of their own.
func ArgParts() int {
	a, b := splitParts(box{[]int{1}, []int{2}})
	a[0] = 5
	return b[0]
}

// Head has a new value from its own old one.
func Head() int {
	h := &node{n: 1, next: &node{n: 2}}
	h = h.next
	h.n = 5
	return h.n
}

type table struct {
	m map[string]int
	n int
}

func twoTables() (table, table) {
	t := table{map[string]int{}, 1}
	return t, t
}

// Copies: the write is not to the memory that the two values share.
func Copies() int {
	a, b := twoTables()
	a.n = 5
	return b.n*10 + a.n
}

type graph struct{ adj [][]int }

// Edge: each row has a new value from its own old one.
func (g *graph) Edge(a, b int) {
	if a < 0 || b < 0 || a >= len(g.adj) || b >= len(g.adj) {
		return
	}
	g.adj[a] = append(g.adj[a], b)
	g.adj[b] = append(g.adj[b], a)
}

type reuse struct{ a []int }

// The end of x[1:] is the end of x, an append to x[:i:i] makes a new
// slice, and append reads its arguments before it writes (issue #977).
//
//lean:ensures true
func ReuseTail() int {
	p := &reuse{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[1:], 9)
	return b[1]
}

//lean:ensures true
func ReuseFull() int {
	p := &reuse{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[:1:1], 9)
	return b[1]
}

//lean:ensures true
func ReuseFullTo(i int) int {
	p := &reuse{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[:i:i], 9)
	return b[1]
}

//lean:ensures true
func ReuseRead() int {
	p := &reuse{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[:0], b[2])
	return p.a[0]
}

func reuseTwo() ([]int, []int) {
	s := []int{1, 2, 3}
	return s, s
}

//lean:ensures true
func ReusePairRead() int {
	a, b := reuseTwo()
	a = append(a[:0], b[0])
	return a[0]
}

// A literal outside all functions, whose body ends with no return.
var Quiet = func(v []int) {}

var Steps = map[string]func(int) int{"a": func(n int) int { return n + 1 }}

func newRows() [][]int { return [][]int{{0}, {0}} }

// The write is to the row of this pass only.
//
//lean:ensures true
func RangeNewRows() int {
	n := 0
	for _, p := range newRows() {
		p[0] += 5
		n += p[0]
	}
	return n
}

func oneRow() [][]int {
	s := make([]int, 1)
	return [][]int{s, s}
}

//lean:ensures true
func RangeRead() int {
	n := 0
	for _, p := range oneRow() {
		n += p[0]
	}
	return n
}

//lean:ensures true
func CopyInts() int {
	a, b := []int{1}, []int{0}
	n := copy(b, a)
	b[0] = 5
	return a[0] * n
}

type twoRows struct{ a, b []int }

//lean:ensures true
func PointerTwo() int {
	t := twoRows{make([]int, 1), make([]int, 1)}
	u := &t
	u.a[0] = 5
	return t.b[0] + u.a[0]
}

// A swap in a loop moves the elements, and gives no memory a second name, also
// if both indexes are the same.
//
//lean:ensures true
func SwapFirst() int {
	r := [][]int{{3}, {1}, {2}}
	//lean:invariant len(r) == 3
	for i := range 3 {
		r[0], r[i] = r[i], r[0]
	}
	r[0][0]++
	return r[0][0]*10 + r[1][0]
}

//lean:ensures true
func BubbleSort() int {
	r := [][]int{{3}, {1}, {2}}
	//lean:invariant 0 <= i && i <= 3 && len(r) == 3
	//lean:decreases 3 - i
	for i := 0; i < 3; i++ {
		//lean:invariant 0 <= j && j <= 2 && len(r) == 3
		//lean:decreases 2 - j
		for j := 0; j < 2; j++ {
			if len(r[j]) > len(r[j+1]) {
				r[j], r[j+1] = r[j+1], r[j]
			}
		}
	}
	r[0][0] = 7
	return r[1][0]
}

//lean:ensures len(r) == len(old(r))
func insertionSort(r [][]int) {
	//lean:invariant 1 <= i && len(r) == len(old(r))
	//lean:decreases len(r) - i
	for i := 1; i < len(r); i++ {
		//lean:invariant 0 <= j && j <= i && len(r) == len(old(r))
		//lean:decreases j
		for j := i; j > 0; j-- {
			r[j], r[j-1] = r[j-1], r[j]
		}
	}
}

//lean:ensures true
func InsertionSort() int {
	r := [][]int{{3}, {1}, {2}}
	insertionSort(r)
	r[0][0] = 7
	return r[1][0]
}

//lean:requires 0 <= j && j < 2
//lean:ensures true
func RotateThree(j int) int {
	r := [][]int{{3}, {1}, {2}, {4}}
	r[j], r[j+1], r[j+2] = r[j+1], r[j+2], r[j]
	r[0][0] = 7
	return r[1][0]
}

//lean:requires 0 <= i && i < 2 && 0 <= j && j < 2
//lean:ensures true
func SwapTwo(i, j int) int {
	r := []reuse{{a: []int{1}}, {a: []int{2}}}
	q := []reuse{{a: []int{3}}, {a: []int{4}}}
	r[i].a, r[j].a, q[i].a, q[j].a = r[j].a, r[i].a, q[j].a, q[i].a
	r[0].a[0] = 7
	q[0].a[0] = 8
	return r[1].a[0] + q[1].a[0]
}

// The elements of the part share no memory, or nothing writes them (issue #968).
func tailApart() [][]int { t := [][]int{{1}, {0}, {0}}[1:]; return t }

//lean:ensures true
func TailApart() int {
	t := tailApart()
	t[0][0] = 5
	return t[1][0]
}

func tailRead() [][]int {
	s := make([]int, 2)
	t := [][]int{{1}, s, s}[1:]
	return t
}

//lean:ensures true
func TailRead() int {
	t := tailRead()
	return t[1][0]
}

// The elements that move share no memory, or nothing writes them (issue #964).
//
//lean:ensures true
func DeleteApart() int {
	t := [][]int{{1}, {0}, {0}}
	t = slices.Delete(t, 0, 1)
	t[0][0] = 5
	return t[1][0]
}

//lean:ensures true
func InsertApart() int {
	t := [][]int{{1}, {0}, {0}}
	t = slices.Insert(t, 0, []int{3})
	t[0][0] = 5
	return t[2][0]
}

//lean:ensures true
func DeleteRead() int {
	s := make([]int, 2)
	t := [][]int{{1}, s, s}
	t = slices.Delete(t, 0, 1)
	return t[1][0]
}

// The parts that a function moves share no memory, or nothing writes them, or it
// moves none (issue #963).
type rowsT struct {
	xs [][]int
	n  int
}

func (t *rowsT) pop() { t.xs = t.xs[1:] }

func (t *rowsT) count() { t.n++ }

//lean:ensures true
func PopApart() int {
	t := rowsT{xs: [][]int{{1}, {0}, {0}}}
	t.pop()
	t.xs[0][0] = 5
	return t.xs[1][0]
}

//lean:ensures true
func PopRead() int {
	s := make([]int, 2)
	t := rowsT{xs: [][]int{{1}, s, s}}
	t.pop()
	return t.xs[1][0]
}

//lean:ensures true
func CountMovesNone() int {
	s := make([]int, 2)
	t := rowsT{xs: [][]int{{1}, s, s}}
	t.count()
	t.xs[0][0] = 5
	return t.xs[1][0] + t.n
}

func (t *rowsT) popNew() []int {
	t.xs = t.xs[1:]
	return []int{0}
}

// The result shares nothing with the parts that move.
//
//lean:ensures true
func PopNew() int {
	s := make([]int, 2)
	t := rowsT{xs: [][]int{{1}, s, s}}
	v := t.popNew()
	v[0] = 5
	return t.xs[0][0]
}

type pairT struct{ a, b []int }

type pairsT struct {
	p, q pairT
	r    []int
}

func (t *pairsT) swap() { t.p, t.q = t.q, t.p }

// The call moves the part that t.r shares to t.q.a, and not to t.q.b.
//
//lean:ensures true
func SwapPart() int {
	s := make([]int, 2)
	t := pairsT{p: pairT{a: s, b: []int{0}}, q: pairT{a: []int{0}, b: []int{0}}, r: s}
	t.swap()
	t.q.b[0] = 5
	return t.r[0]
}

// A call before the append has read its argument, and len reads no element (issue #982).
func sameInts() ([]int, []int) {
	s := []int{1}
	return s, s
}

func firstOf(x []int) int {
	if len(x) > 0 {
		return x[0]
	}
	return 0
}

//lean:ensures true
func CallThenAppend() int {
	a, b := sameInts()
	y, x := firstOf(b), append(a[:0], 5)
	return x[0]*10 + y
}

//lean:ensures true
func AppendAndLen() int {
	a, b := sameInts()
	x, y := append(a[:0], 5), len(b)
	return x[0]*10 + y
}

//lean:ensures true
func AppendApart() int {
	a, b := []int{1}, []int{1}
	x, y := append(a[:0], 5), firstOf(b)
	return x[0]*10 + y
}

//lean:ensures true
func AppendOwnRest() int {
	a := []int{1, 2, 3}
	a = append(a[:0], a[2])
	return a[0]
}

// The target of the append is no read of its memory.
//
//lean:ensures true
func AppendToTarget() int {
	i := []int{0, 0}
	r := [][]int{{1}, {2}}
	r[i[0]] = append(r[i[0]][:0], 7)
	t := box{a: []int{1}, b: []int{2}}
	t.a = append(t.a[:0], 8)
	return r[0][0] + t.a[0] + t.b[0]
}

// This append writes past the length of a, where a[0] is not.
//
//lean:ensures true
func AppendPastEnd() int {
	a := []int{1}
	x, y := append(a, 5), a[0]
	return x[1]*10 + y
}

// t.b shares nothing with a.
//
//lean:ensures true
func AppendOtherField() int {
	a, b := sameInts()
	t := box{a: b, b: []int{2}}
	x, y := append(a[:0], 5), t.b[0]
	return x[0]*10 + y
}

type listT struct{ a []int }

// The length of a slice is not in its elements, and a literal that is called on the
// left has run.
//
//lean:ensures true
func AppendAndLenField() int {
	t := &listT{a: []int{1}}
	x, y := append(t.a[:0], 5), len(t.a)
	return x[0]*10 + y
}

//lean:ensures true
func LitCallThenAppend() int {
	a, b := sameInts()
	y, x := func() int { return b[0] }(), append(a[:0], 5)
	return x[0]*10 + y
}

type cutT struct{ a, b []int }

//lean:requires t != nil && len(t.a) > 0
func (t *cutT) cutA() { t.a = t.a[:1] }

// cutA does not write the elements, and the fields of u share nothing.
//
//lean:ensures true
func CutFields() int {
	s := []int{1, 2}
	t := &cutT{a: s, b: s}
	t.cutA()
	u := &cutT{a: []int{3, 4}, b: []int{5, 6}}
	u.cutA()
	u.a = append(u.a, 9)
	return len(t.a) + t.b[1] + u.a[1] + u.b[1]
}
