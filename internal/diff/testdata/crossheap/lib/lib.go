// Package lib has a list with //lean:heap nodes and a package-level variable that changes
// (TestCrossHeap).
package lib

//lean:heap
type node struct {
	v    int8
	next *node
}

type List struct {
	head *node
	n    int
}

var total int

func New() *List { return &List{} }

func (l *List) Add(v int8) {
	l.head = &node{v: v, next: l.head}
	l.n++
	total++
}

//lean:may_panic
func (l *List) SetFirst(v int8) { l.head.v = v }

//lean:may_panic
func (l *List) First() int8 { return l.head.v }

//lean:may_panic
func (l *List) Pop() int8 {
	v := l.head.v
	l.head = l.head.next
	l.n--
	return v
}

func (l *List) Len() int { return l.n }

func Total() int { return total }

func Reset() { total = 0 }

//lean:may_panic
func Write(xs []int8, m map[string]int) {
	xs[0] += 9
	m["a"] += total
	total++
}
