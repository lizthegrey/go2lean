// Package lib has a list with //lean:heap nodes and a package-level variable that changes, for
// the packages use and reject (issue #1566).
package lib

//lean:heap
type node struct {
	v    int
	a    any
	next *node
}

type List struct {
	head *node
	buf  []int
	n    int
}

var total int

func New() *List { return &List{} }

//lean:requires l != nil
//lean:ensures l != nil && l.head != nil && l.head.v == v
func (l *List) Add(v int) {
	l.head = &node{v: v, next: l.head}
	l.n++
	total++
}

//lean:requires l != nil && l.head != nil
//lean:ensures l.head.v == v
func (l *List) SetFirst(v int) { l.head.v = v }

//lean:requires l != nil && l.head != nil
//lean:ensures result == l.head.v
func (l *List) First() int { return l.head.v }

func (l *List) AddAny(a any) { l.head = &node{a: a, next: l.head} }

func (l *List) SetBuf(b []int) { l.buf = b; total++ }

func (l *List) Buf() []int { total++; return l.buf }

//lean:may_panic
func (l *List) WriteBuf(v int) { l.buf[0] = v; total++ }

func (l *List) Each(f func(int)) { total++; f(l.n) }

func Total() int { return total }

func Inc() { total++ }

//lean:may_panic
func Write(xs []int, m map[string]int) { xs[0] = 9; m["a"] = total; total++ }

func Id(xs []int) []int { total++; return xs }

func First[T any](x T) T { total++; return x }
