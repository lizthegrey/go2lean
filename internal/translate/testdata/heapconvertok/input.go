// Package heapconvertok has conversions in code that go2lean leaves out and that give no
// //lean:heap node a second name (issue #1730).
package heapconvertok

//lean:heap
type a struct{ n int }

//lean:heap
type b struct{ n int }

type pa *a

type plain struct{ n int }

//lean:requires p != nil && q != nil
//lean:ensures r == 1
func f(p *a, q *b) (r int) {
	p.n = 1
	q.n = 2
	return p.n
}

// A copy is a new node.
func Copy() int {
	p := &a{}
	q := b(*p)
	return f(p, &q)
}

// The same type, and nil.
func Same(ch chan int) int {
	<-ch
	p := pa(&a{})
	return f((*a)(p), &b{}) + f(p, (*b)(nil))
}

// A pointer to a plain type is no node.
func Read(p *a, ch chan int) int {
	<-ch
	return (*plain)(p).n
}

//lean:heap
type list struct {
	size int
	free []int
}

// Another name for the only marked type with these fields.
type List list

func New(ch chan int) *List {
	<-ch
	return (*List)(&list{})
}

func (l *List) Grow(ch chan int) {
	<-ch
	(*list)(l).grow()
}

//lean:requires l != nil
//lean:ensures l.size == old(l.size) + 1
//lean:may_panic
func (l *list) grow() { l.size++ }

// A value with the fields of a marked type, as a type argument, is in no node.
//
//lean:heap
type lone struct{ f, g uint16 }

type Lone struct{ f, g uint16 }

func id[T any](v T) T { return v }

//lean:ensures true
func h(p *lone) uint16 {
	if p == nil {
		return 0
	}
	return p.f
}

func (l *Lone) H() uint16 { return h((*lone)(l)) + id(*l).g }
