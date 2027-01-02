// Package sharepairsreject has writes to memory that has two names, where
// both names come from a third one (issue #913). In Go each write is seen
// through both names; the model has two copies.
package sharepairsreject

import "slices"

import "cmp"

type T struct{ s []int }

type P struct{ a, b []int }

type N struct{ n int }

func two() (a, b []int) {
	s := make([]int, 1)
	return s, s
}

func Results() int {
	s, t := two()
	s[0] = 5
	return t[0]
}

func inStruct() ([]int, T) {
	s := make([]int, 1)
	return s, T{s}
}

func InStruct() int {
	s, t := inStruct()
	s[0] = 5
	return t.s[0]
}

func sub() ([]int, []int) {
	s := make([]int, 2)
	return s, s[:1]
}

func SubSlice() int {
	s, t := sub()
	s[0] = 5
	return t[0]
}

func parts() ([]int, []int) {
	s := make([]int, 2)
	return s[:1], s[1:]
}

// Append writes the memory of the other part.
func Append() int {
	s, t := parts()
	s = append(s, 5)
	return t[0] + len(s)
}

func fields() P {
	s := make([]int, 1)
	return P{s, s}
}

func Fields() int {
	p := fields()
	p.a[0] = 5
	return p.b[0]
}

func pointers() (*N, *N) {
	s := &N{}
	return s, s
}

func Pointers() int {
	s, t := pointers()
	s.n = 5
	return t.n
}

func maps() (map[int]int, map[int]int) {
	m := map[int]int{}
	return m, m
}

func Maps() int {
	s, t := maps()
	s[1] = 5
	return t[1]
}

func dup(s []int) ([]int, []int) { return s, s }

func Argument() int {
	s, t := dup(make([]int, 1))
	s[0] = 5
	return t[0]
}

func through() ([]int, []int) {
	a, b := two()
	return b, a
}

func Through() int {
	s, t := through()
	s[0] = 5
	return t[0]
}

func id(s []int) []int { return s }

func ids() ([]int, []int) {
	s := make([]int, 1)
	return id(s), id(s)
}

func Ids() int {
	s, t := ids()
	s[0] = 5
	return t[0]
}

func Locals() int {
	v := make([]int, 1)
	s, t := v, v
	s[0] = 5
	return t[0]
}

func Literal() int {
	v := make([]int, 1)
	p := P{v, v}
	p.a[0] = 5
	return p.b[0]
}

func Elements() int {
	v := make([]int, 1)
	p := [][]int{v, v}
	p[0][0] = 5
	return p[1][0]
}

func table() [][]int {
	v := make([]int, 1)
	var out [][]int
	//lean:invariant true
	for range 2 {
		out = append(out, v)
	}
	return out
}

func Table() int {
	p := table()
	p[0][0] = 5
	return p[1][0]
}

func set(p *P) {
	v := make([]int, 1)
	p.a, p.b = v, v
}

func Set() int {
	p := &P{}
	set(p)
	p.a[0] = 5
	return p.b[0]
}

func Loop() int {
	s, t := two()
	n := 0
	//lean:invariant true
	//lean:decreases 2 - i
	for i := 0; i < 2; i++ {
		n += t[0]
		s[0] = 5
	}
	return n
}

func bump(s []int) int {
	s[0]++
	return s[0]
}

func Call() int {
	s, t := two()
	n := bump(s)
	return n + t[0]
}

func pair2(s, t []int) int {
	s[0] = 5
	return t[0]
}

func Arguments() int {
	s, t := two()
	return pair2(s, t)
}

func reader() ([]int, func() int) {
	s := make([]int, 1)
	return s, func() int { return s[0] }
}

func Captured() int {
	s, f := reader()
	s[0] = 5
	return f()
}

type stack[T any] struct{ items []T }

func (s *stack[T]) push(v T) { s.items = append(s.items, v) }

func Generic() int {
	s := &stack[[]int]{}
	v := []int{1}
	s.push(v)
	s.push(v)
	s.items[0][0] = 5
	return s.items[1][0]
}

func GenericArg() int {
	s := &stack[[]int]{}
	v := []int{1}
	s.push(v)
	v[0] = 5
	return s.items[0][0]
}

func setAll(xs ...[]int) { xs[0][0] = 5 }

// Variadic: the caller sees the write behind an argument.
func Variadic() int {
	s := make([]int, 1)
	setAll(s)
	return s[0]
}

type twin interface{ Twin() ([]int, []int) }

type own struct{ n int }

func (o own) Twin() ([]int, []int) {
	s := make([]int, o.n)
	return s, s
}

func Interface(t twin) int {
	a, b := t.Twin()
	a[0] = 5
	return b[0]
}

func apply(f func() ([]int, []int)) int {
	a, b := f()
	a[0] = 5
	return b[0]
}

func Value() int { return apply(two) }

func FuncLit() int {
	return apply(func() ([]int, []int) {
		s := make([]int, 1)
		return s, s
	})
}

// The variables of the package start with pairs.
var base = []int{0}

var left, right = base, base

func Globals() int {
	left[0] = 5
	return right[0]
}

var one = []int{0}

var both = P{one, one}

func GlobalFields() int {
	both.a[0] = 5
	return both.b[0]
}

func (t T) get() int { return t.s[0] }

func methodValue() (T, func() int) {
	t := T{[]int{1}}
	return t, t.get
}

func MethodValue() int {
	t, f := methodValue()
	t.s[0] = 5
	return f()
}

func Or() int {
	a, b := &N{}, &N{n: 1}
	x, y := cmp.Or(a, b), cmp.Or(a, b)
	x.n = 5
	return y.n
}

func (s *stack[T]) pushAll(vs ...T) { s.items = append(s.items, vs...) }

func GenericVariadic() int {
	s := &stack[[]int]{}
	v := []int{1}
	s.pushAll(v, v)
	s.items[0][0] = 5
	return s.items[1][0]
}

func fieldPtr() (*N, *int) {
	e := &N{}
	return e, &e.n
}

func FieldPointer() int {
	p, q := fieldPtr()
	p.n = 5
	return *q
}

func ElemPointer() int {
	p, q := func() ([]int, *int) {
		t := make([]int, 2)
		return t, &t[1]
	}()
	p[1] = 5
	return *q
}

var makeTwo = twoValue

func twoValue() ([]int, []int) {
	s := make([]int, 1)
	return s, s
}

func PackageValue() int {
	a, b := makeTwo()
	a[0] = 5
	return b[0]
}

func split(p P) ([]int, []int) { return p.a, p.b }

// ArgParts: the two names are two parts of one argument.
func ArgParts() int {
	s := make([]int, 1)
	a, b := split(P{s, s})
	a[0] = 5
	return b[0]
}

func applyParts(f func(P) ([]int, []int)) int {
	s := make([]int, 1)
	a, b := f(P{s, s})
	a[0] = 5
	return b[0]
}

func applyFields(f func(P) ([]int, []int)) int {
	a, b := f(fields())
	a[0] = 5
	return b[0]
}

// rotate: the pair is there after more than one pass.
func rotate(n int) ([]int, []int) {
	a, b, c, d := []int{1}, []int{2}, []int{3}, []int{4}
	//lean:invariant true
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		b = c
		c = d
		d = a
	}
	return a, b
}

func Rotate() int {
	a, b := rotate(3)
	a[0] = 5
	return b[0]
}

func stop(n int) ([]int, []int) {
	a, b := []int{1}, []int{2}
	//lean:invariant true
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		b = a
		if i > 0 {
			break
		}
		b = []int{3}
	}
	return a, b
}

func Break() int {
	a, b := stop(2)
	a[0] = 5
	return b[0]
}

func pick(n int) ([]int, []int) {
	a, b := []int{1}, []int{2}
	switch n {
	case 1:
		b = a
	case 2:
		b = []int{3}
	}
	return a, b
}

func Switch() int {
	a, b := pick(1)
	a[0] = 5
	return b[0]
}

// Early calls a function that calls one that is declared after it.
func Early() int {
	a, b := early1()
	a[0] = 5
	return b[0]
}

func early1() ([]int, []int) { return early2() }

func early2() ([]int, []int) { return two() }

func Copy() int {
	s := [][]int{{1}, {2}}
	t := make([][]int, 2)
	copy(t, s)
	s[0][0] = 5
	return t[0][0]
}

// ResultParts: the parts of the argument share memory with each other.
func ResultParts() int {
	a, b := split(fields())
	a[0] = 5
	return b[0]
}

func rows(n int) ([][]int, []int) {
	s := []int{1}
	var r [][]int
	//lean:invariant true
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		r = append(r, s)
	}
	return r, s
}

// Index: the assignment changes one row, and it is not known which one.
func Index(i int) int {
	r, s := rows(2)
	if i < 0 || i >= len(r) {
		return 0
	}
	r[i] = []int{9}
	s[0] = 5
	return r[1][0]
}

func skip(xs []int) ([]int, []int) {
	a, b := []int{1}, []int{2}
	//lean:invariant true
	for _, x := range xs {
		b = a
		if x > 0 {
			continue
		}
		b = []int{3}
	}
	return a, b
}

func Continue() int {
	a, b := skip([]int{0, 1})
	a[0] = 5
	return b[0]
}

func (p *P) swap() { p.a, p.b = p.b, p.a }

func withField() (P, []int) {
	s := []int{1}
	return P{s, []int{2}}, s
}

// Moved: the call moves the shared memory to the other field.
func Moved() int {
	p, s := withField()
	p.swap()
	p.b[0] = 5
	return s[0]
}

func rowOf(n int) ([][]int, []int) {
	r := [][]int{{1}, {2}, {3}}
	l := r[0]
	//lean:invariant true
	//lean:decreases n - i
	for i := 0; i < n && i < len(r); i++ {
		l = r[i]
	}
	return r, l
}

func LoopRow() int {
	r, l := rowOf(2)
	r[1][0] = 5
	return l[0]
}

func repeat(x [][]int) (o [][]int) {
	//lean:invariant true
	for range 2 {
		//lean:invariant true
		for _, r := range x {
			o = append(o, r)
		}
	}
	return
}

func Passes() int {
	a := repeat([][]int{{0}})
	a[0][0] = 5
	return a[1][0]
}

func noDefault(k int) P {
	s := make([]int, 1)
	switch k {
	case 0:
		return P{a: s}
	case 1:
		return P{b: s}
	}
	return P{s, s}
}

func NoDefault() int {
	p := noDefault(2)
	p.a[0] = 5
	return p.b[0]
}

func fill[T any](a []T, v T) {
	//lean:invariant true
	for i := range a {
		a[i] = v
	}
}

func GenericFill() int {
	a := make([][]int, 2)
	fill(a, []int{1})
	a[0][0] = 5
	return a[1][0]
}

type grid struct{ rows [][]int }

func (g *grid) set(i, j, v int) { g.rows[i][j] = v }

// Deep: the callee writes three levels behind its argument.
func Deep() int {
	r := []int{1}
	g := &grid{rows: [][]int{r}}
	g.set(0, 0, 5)
	return r[0]
}

func DeepCopy() int {
	g := &grid{rows: [][]int{{1}}}
	r := g.rows[0]
	g.set(0, 0, 5)
	return r[0]
}

func setCube(g [][][]int, v int) { g[0][0][0] = v }

func Cube() int {
	g := [][][]int{{{1}}}
	r := g[0][0]
	setCube(g, 5)
	return r[0]
}

type tool[T any] struct{ n T }

func (t *tool[T]) add(a []T, v T) []T { return append(a, v) }

// GenericAppend: each append writes the same element.
func GenericAppend() int {
	t := &tool[int]{}
	a := make([]int, 1, 4)
	b := t.add(a, 2)
	c := t.add(a, 3)
	return b[1]*10 + c[1]
}

type kept struct {
	a []int
	m map[string]int
}

// fill gives the caller s, and then writes it through its other name.
func (k *kept) fill() {
	s, t := two()
	k.a = s
	t[0] = 5
}

func (k *kept) fillMap() {
	s, t := twoMaps()
	k.m = s
	t["x"] = 5
}

func twoMaps() (map[string]int, map[string]int) {
	m := map[string]int{}
	return m, m
}

func fillRow(rows [][]int) {
	s, t := two()
	rows[0] = s
	t[0] = 5
}

func pushRow(st *stack[[]int]) {
	s, t := two()
	st.push(s)
	t[0] = 5
}

func fillTwo(p, q *kept) {
	s, t := two()
	p.a = s
	t[0] = 5
	q.a = []int{t[0]}
}

func rowPair() [][]int {
	s := []int{1}
	return [][]int{{0}, s, s}
}

// Shifted: b[0] is x[1], which has the memory of x[2].
func Shifted() int {
	x := rowPair()
	b := x[1:]
	u, v := b[0], x[2]
	u[0] = 5
	return v[0]
}

func ContinuePair() int {
	a, b := []int{1}, []int{2}
	//lean:invariant true
	for i := range 2 {
		if i == 0 {
			a, b = dup(make([]int, 1))
			continue
		}
		a[0] = 5
	}
	return b[0]
}

// The function of a literal gets the variables by their addresses.
func LiteralWrites() int {
	a, b := two()
	n := 0
	f := func() {
		a[0] = 5
		n++
	}
	f()
	return b[0] + n
}

func LiteralSets() int {
	var a, b []int
	f := func() { a, b = two() }
	f()
	a[0] = 5
	return b[0]
}

func LiteralStores() int {
	var a []int
	f := func() {
		s, t := two()
		a = s
		t[0] = 5
	}
	f()
	return a[0]
}

// An append to x[:i] writes the elements of x from i (issue #977).
func Reuse() int {
	p := &P{a: []int{0}}
	b := p.a
	p.a = append(p.a[:0], 5)
	return b[0]
}

func ReusePart() int {
	p := &P{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[:1], 9)
	return b[1]
}

func ReuseRow() int {
	r := [][]int{{1}}
	b := r[0]
	r[0] = append(r[0][:0], 5)
	return b[0]
}

func ReuseStruct() int {
	p := &P{a: []int{1}}
	q := *p
	p.a = append(p.a[:0], 5)
	return q.a[0]
}

func ReusePair() int {
	a, b := two()
	a = append(a[:0], 5)
	return b[0] + len(a)
}

func ReuseNew() int {
	p := &P{a: []int{1}}
	b := p.a
	x := append(p.a[:0], 5)
	return b[0] + len(x)
}

type reuseNode struct{ n int }

type reuseNodes struct{ a []*reuseNode }

func newReuseNode(n int) *reuseNode { return &reuseNode{n: n} }

func ReusePointers() int {
	x := newReuseNode(1)
	p := &reuseNodes{}
	p.a = append(p.a, x)
	b := p.a
	y := newReuseNode(5)
	p.a = append(p.a[:0], y)
	return b[0].n
}

func ReuseResult() int {
	p := fields()
	p.a = append(p.a[:0], 5)
	return p.b[0]
}

func ReuseParen() int {
	p := &P{a: []int{1}}
	b := p.a
	p.a = append((p.a[:0]), 5)
	return b[0]
}

func ReuseCap() int {
	p := &P{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[:1:2], 9)
	return b[1]
}

func ReuseTwice() int {
	p := &P{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[:2][1:], 5)
	return b[2]
}

type Buf struct {
	b []int
	n int
}

func shift(src, dst []int) int {
	dst[0] = 1
	dst[1] = src[0]
	return 0
}

// The writes of a call in an assignment are not those of the assignment.

func (x *Buf) Define() int {
	t := x.b
	n := shift(t, x.b)
	return n
}

func (x *Buf) Assign() {
	t := x.b
	x.n = shift(t, x.b) + 1
}

func (x *Buf) Blank() {
	t := x.b
	_ = shift(t, x.b)
}

// A result is a pointer to a field of the struct that the other result has, and
// a is a second name of x (issue #1269).

type Num struct{ n int }

func partOf() (*int, *Num) {
	x := &Num{}
	a := x
	return &x.n, a
}

func PartOf() int {
	p, a := partOf()
	*p = 9
	return a.n
}

func ofPart() (*Num, *int) {
	x := &Num{}
	a := x
	return x, &a.n
}

func OfPart() int {
	a, p := ofPart()
	a.n = 9
	return *p
}

// copy in an assignment (issue #965).

func CopyBlank() int {
	a := [][]int{{0}}
	b := make([][]int, 1)
	_ = copy(b, a)
	b[0][0] = 5
	return a[0][0]
}

func CopyCount() int {
	a := [][]int{{0}}
	b := make([][]int, 1)
	n := copy(b, a)
	b[0][0] = 5
	return a[0][0] * n
}

func CopyIf() int {
	a := [][]int{{0}}
	b := make([][]int, 1)
	if n := copy(b, a); n > 0 {
		b[0][0] = 5
	}
	return a[0][0]
}

// The elements of a value with no name can be one memory (issue #966).

func sameRows() [][]int {
	s := make([]int, 1)
	return [][]int{s, s}
}

func RangeCall() int {
	n := 0
	for _, p := range sameRows() {
		p[0] += 5
		n = p[0]
	}
	return n
}

func RangeCopy() int {
	n := 0
	for _, p := range sameRows() {
		n += p[0]
		copy(p, []int{5})
	}
	return n
}

func sameEntries() map[int][]int {
	s := make([]int, 1)
	return map[int][]int{1: s, 2: s}
}

func RangeMap() int {
	n := 0
	for _, p := range sameEntries() {
		p[0]++
		n = p[0]
	}
	return n
}

// A pointer to the variable, or to the element, that has the two names (issue
// #967).

func PointerVar() int {
	p := fields()
	u := &p
	u.a[0] = 5
	return p.b[0]
}

func PointerElem() int {
	ps := []P{fields()}
	u := &ps[0]
	u.a[0]++
	return u.b[0]
}

func setFirst(s []int) { s[0] = 5 }

func PointerCall() int {
	p := fields()
	u := &p
	setFirst(u.a)
	return u.b[0]
}

type holder struct{ in P }

func PointerField() int {
	h := holder{in: fields()}
	u := &h
	v := &u.in
	v.a[0] = 5
	return h.in.b[0]
}

// A swap moves the memory: after it, y is the second name of b and not of a.

func reuseThree() ([]int, []int, []int) {
	s := []int{1, 2}
	return s, s, []int{3, 4}
}

func SwapRead() int {
	a, y, b := reuseThree()
	a, b = b, a
	y[0] = 5
	return b[0]
}

func RotateRead() int {
	a, y, b := reuseThree()
	c := []int{6, 7}
	a, b, c = c, a, b
	y[0] = 5
	return b[0]
}

// If a and b are the same, r[a] and r[c] get one element.
func RotateSame(a, b, c int) int {
	r := [][]int{{3}, {1}, {2}}
	r[a], r[b], r[c] = r[c], r[a], r[b]
	r[a][0] = 9
	return r[c][0]
}

func SwapLoop() int {
	a, y, b := reuseThree()
	r := [][]int{a, y, b}
	for i := range 3 {
		r[0], r[i] = r[i], r[0]
	}
	r[2][0] = 5
	return r[0][0]
}

// The same with a result of a function (issue #963).
func sameBytes(b []byte) []byte { return b }

func SwapNew() byte {
	b := []byte{7}
	p := sameBytes(b)
	q := []byte{1}
	p, q = q, p
	b[0]++
	return q[0]
}

// A slice expression of a call or of a literal gives each element another index
// (issue #968).
func threeRows() [][]int {
	s := make([]int, 2)
	return [][]int{{1}, s, s}
}

func tailOfCall() [][]int { t := threeRows()[1:]; return t }

func TailOfCall() int {
	t := tailOfCall()
	t[0][0] = 5
	return t[1][0]
}

type tailRow struct{ a []int }

func tailOfLit() []tailRow {
	s := make([]int, 2)
	t := []tailRow{{}, {a: s}, {a: s}}[1:]
	return t
}

func TailOfLit() int {
	t := tailOfLit()
	t[0].a[0] = 5
	return t[1].a[0]
}

func tailFrom(n int) [][]int {
	if n < 0 || n > 3 {
		return nil
	}
	t := threeRows()[n:][0:]
	return t
}

func TailFrom() int {
	t := tailFrom(1)
	t[0][0] = 5
	return t[1][0]
}

func tailOfParam(a []int) [][]int { t := [][]int{{1}, a}[1:]; return t }

func TailOfParam() int {
	a := make([]int, 2)
	t := tailOfParam(a)
	a[0] = 5
	return t[0][0]
}

// Only one of the two parts that share memory has the lower index.
type twoParts struct{ a, b []int }

func threeParts() []twoParts {
	s := make([]int, 2)
	return []twoParts{{}, {a: s, b: []int{0}}, {a: []int{0}, b: s}}
}

func tailOfParts() []twoParts { t := threeParts()[1:]; return t }

func WriteFirstPart() int {
	t := tailOfParts()
	t[0].a[0] = 5
	return t[1].b[0]
}

func WriteSecondPart() int {
	t := tailOfParts()
	t[1].b[0] = 5
	return t[0].a[0]
}

// These functions of slices move the elements (issue #964).
func DeleteMoves() int {
	t := threeRows()
	t = slices.Delete(t, 0, 1)
	t[0][0] = 5
	return t[1][0]
}

func DeleteFuncMoves() int {
	t := threeRows()
	t = slices.DeleteFunc(t, func(r []int) bool { return len(r) == 1 })
	t[0][0] = 5
	return t[1][0]
}

func CompactFuncMoves() int {
	s := make([]int, 2)
	t := [][]int{{1}, {1}, s, s}
	t = slices.CompactFunc(t, func(a, b []int) bool { return len(a) == 1 && len(b) == 1 })
	t[1][0] = 5
	return t[2][0]
}

func InsertMoves() int {
	s := make([]int, 2)
	t := [][]int{s, s, {1}}
	t = slices.Insert(t, 0, []int{3}, []int{4})
	t[2][0] = 5
	return t[3][0]
}

func ReplaceMoves() int {
	t := threeRows()
	t = slices.Replace(t, 0, 1)
	t[0][0] = 5
	return t[1][0]
}

// A function moves the parts of its argument (issue #963).
type rowsT struct{ xs [][]int }

func (t *rowsT) pop() { t.xs = t.xs[1:] }

func (t *rowsT) popTwo() {
	t.pop()
	t.pop()
}

func PopMoves() int {
	t := rowsT{threeRows()}
	t.pop()
	t.xs[0][0] = 5
	return t.xs[1][0]
}

func PopTwoMoves() int {
	s := make([]int, 2)
	t := rowsT{[][]int{{1}, {1}, s, s}}
	t.popTwo()
	t.xs[0][0] = 5
	return t.xs[1][0]
}

type stackOf[E any] struct{ xs []E }

func (t *stackOf[E]) pop() { t.xs = t.xs[1:] }

func PopGenericMoves() int {
	t := stackOf[[]int]{threeRows()}
	t.pop()
	t.xs[0][0] = 5
	return t.xs[1][0]
}

type threeFields struct{ a, b, c []int }

func newFields() threeFields {
	s := make([]int, 2)
	return threeFields{a: s, b: s, c: []int{0, 0}}
}

func (t *threeFields) swap() { t.b, t.c = t.c, t.b }

func (t *threeFields) rotate() { t.a, t.b, t.c = t.c, t.a, t.b }

func SwapMoves() int {
	t := newFields()
	t.swap()
	t.c[0] = 5
	return t.a[0]
}

func RotateMoves() int {
	t := newFields()
	t.rotate()
	t.c[0] = 5
	return t.b[0]
}

// The rest of a statement can run after an append in it, or before (issue #982).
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

func sameSlice(x []int) []int { return x }

func AppendThenCall() int {
	a, b := sameInts()
	x, y := append(a[:0], 5), firstOf(b)
	return x[0]*10 + y
}

func ReadThenAppend() int {
	a, b := sameInts()
	y, x := b[0], append(a[:0], 5)
	return x[0]*10 + y
}

func AliasThenAppend() int {
	a, b := sameInts()
	y, x := sameSlice(b), append(a[:0], 5)
	return x[0]*10 + y[0]
}

func AppendThenSelf() int {
	a := []int{1}
	x, y := append(a[:0], 5), a[0]
	return x[0]*10 + y
}

func AppendThenField() int {
	s := []int{1}
	t := reuse982{s, s}
	x, y := append(t.a[:0], 5), t.b[0]
	return x[0]*10 + y
}

type reuse982 struct{ a, b []int }

func AppendCopy() int {
	p := &reuse982{a: []int{1}}
	b := p.a
	x, y := append(p.a[:0], 5), b[0]
	return x[0]*10 + y
}

func AppendLonger() int {
	a, b := longerInts()
	x, y := append(a, 5), b[1]
	return x[1]*10 + y
}

func longerInts() ([]int, []int) {
	s := []int{1, 1}
	return s[:1], s
}

func AppendThenWrite() int {
	a, b := sameInts()
	x := []int{0}
	x, b[0] = append(a[:0], 5), 1
	return x[0]
}

func IndexBesideAppend() int {
	a, b := sameInts()
	x, r := []int{0}, []int{0, 0}
	x, r[b[0]] = append(a[:0], 0), 7
	return x[0] + r[1]
}

func DeleteThenRead() int {
	s := []int{1, 5}
	t := reuse982{s, s}
	x, y := slices.Delete(t.a, 0, 1), t.b[0]
	return x[0]*10 + y
}

// The parts that move have the type of a type parameter (issue #963).
type threeOf[E any] struct{ a, b, c E }

func (t *threeOf[E]) swap() { t.a, t.b = t.b, t.a }

func newThreeOf() threeOf[[]int] {
	s := make([]int, 2)
	return threeOf[[]int]{[]int{1}, s, s}
}

func SwapGenericMoves() int {
	t := newThreeOf()
	t.swap()
	t.a[0] = 5
	return t.c[0]
}

// The argument of len can read an element, and a function literal reads what its body
// does (issue #982).
func AppendThenLenElem() int {
	a := []string{"a"}
	x, y := append(a[:0], "ccc"), len(a[0])
	return len(x) + y
}

func AppendThenLenIndex() int {
	a, b := sameInts()
	r := [][]int{{}, {1}}
	x, y := append(a[:0], 0), len(r[b[0]])
	return len(x) + y
}

func AppendThenLit() int {
	a := []int{1, 2, 3}
	x, y := append(a[:0], 5), func() int { return a[0] }()
	return len(x) + y
}

func LitThenAppend() int {
	a, b := sameInts()
	f, x := func() int { return firstOf(b) }, append(a[:0], 5)
	return x[0]*10 + f()
}

func zeros(n int) []int {
	if n < 0 {
		return nil
	}
	return make([]int, n)
}

func AppendThenLenCall() int {
	a := []int{1, 2, 3}
	x, y := append(a[:0], 5), len(zeros(a[0]))
	return len(x) + y
}

func (p *P) cutA() { p.a = p.a[:1] }

func (p *P) addA() { p.a = append(p.a, 9) }

// cutA makes p.a the shorter of two slices of one array, so the append writes p.b[1].
func CutThenAppend() int {
	s := []int{1, 2}
	p := &P{a: s, b: s}
	p.cutA()
	p.a = append(p.a, 9)
	return p.b[1]
}

func CutThenAppendCall() int {
	s := []int{1, 2}
	p := P{a: s, b: s}
	p.cutA()
	p.addA()
	return p.b[1]
}
