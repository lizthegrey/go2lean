// Package valuerecv has concurrent programs with methods that have a value receiver
// (#928). The end of a name is what the program does.
package valuerecv

type action struct{ port int }

// probe has a field that the model does not have.
type probe struct {
	tcp    *action
	period int
	limit  int
}

func (p probe) getPeriod() int {
	if p.period == 0 {
		return 5
	}
	return p.period
}

func (p probe) getLimit() int {
	if p.limit == 0 {
		return p.getPeriod() * 2
	}
	return p.limit
}

//lean:system
func GetOK() {
	p := &probe{limit: 0}
	done := make(chan int)
	go func() { done <- p.getLimit() }()
	a := p.getPeriod()
	b := <-done
	p.period = 7
	c := p.getLimit()
	_, _, _ = a, b, c
}

type pair struct{ a, b int }

//go:noinline
func (p pair) first() int { return p.a }

//go:noinline
func (p pair) sum() int { return p.a + p.b }

// moved changes its copy.
func (p pair) moved() pair {
	p.a += 10
	p.b = p.a
	return p
}

func (p *pair) inc() { p.a++ }

// twice takes the address of its copy.
func (p pair) twice() int {
	p.inc()
	p.inc()
	return p.a
}

// fork changes its copy in a goroutine.
func (p pair) fork() int {
	done := make(chan int)
	go func() {
		p.a = 50
		done <- 0
	}()
	<-done
	return p.a
}

// send gives the fields to another goroutine.
func (p pair) send(ch chan int) { ch <- p.a*10 + p.b }

//lean:system
func CopyOK() {
	p := pair{1, 2}
	q := p.moved()
	r := q.moved().moved()
	n := p.twice()
	m := p.fork()
	s := pair{b: 4}.sum()
	_, _, _, _ = r, n, m, s
}

// SharedCopyOK does the same with a struct that two goroutines have.
//
//lean:system
func SharedCopyOK() {
	p := &pair{1, 2}
	done := make(chan int)
	go func() { done <- p.twice() }()
	n := p.fork()
	m := <-done
	q := p.moved()
	a, b := p.a, p.b
	_, _, _, _, _ = n, m, q, a, b
}

// FieldRace: first reads only p.a, but Go copies p.b too.
//
//lean:system
func FieldRace() {
	p := &pair{1, 2}
	done := make(chan int)
	go func() {
		p.b = 3
		done <- 0
	}()
	n := p.first()
	<-done
	_ = n
}

// StartOK: go computes the copy before the goroutine starts.
//
//lean:system
func StartOK() {
	p := &pair{1, 2}
	ch := make(chan int)
	go p.send(ch)
	p.a = 5
	n := <-ch
	_ = n
}

type kind string

func (k kind) or(other kind) kind {
	if k == "" {
		return other
	}
	return k
}

type count int8

func (c count) next() count { return c + 1 }

// grow changes its copy, which is a cell, in a goroutine.
func (c count) grow() count {
	done := make(chan int)
	go func() {
		c += 3
		done <- 0
	}()
	<-done
	return c
}

type list []int

func (l list) total() int {
	n := 0
	for _, x := range l {
		n += x
	}
	return n
}

func (l list) first() int { return l[0] }

func (l list) sendFirst(ch chan int) { ch <- l.first() }

// NewListOK: nothing else has the elements of the receivers.
//
//lean:system
func NewListOK() {
	ch := make(chan int)
	n := list{4, 5}.first()
	go list{6}.sendFirst(ch)
	a := <-ch
	l := list{7, 8}
	go l.sendFirst(ch)
	b := l.total()
	c := <-ch
	_, _, _, _ = n, a, b, c
}

type table map[int]int

func (t table) has(k int) bool {
	_, ok := t[k]
	return ok
}

//lean:system
func NamedOK() {
	k := kind("").or("job")
	c := count(127).next()
	d := c.next().next()
	g := c.grow()
	l := list{1, 2, 3}
	n := l.total()
	l[0] = 7
	m := l.total()
	t := table{4: 1}
	has, not := t.has(4), t.has(5)
	_, _, _, _, _, _, _, _ = k, d, n, m, has, not, c, g
}

type outer struct {
	in pair
	n  int
}

func (o outer) all() int { return o.in.a*100 + o.in.b*10 + o.n }

// incAll takes an address in its copy.
func (o outer) incAll() int {
	o.in.inc()
	o.n++
	return o.in.a*100 + o.in.b*10 + o.n
}

//lean:system
func NestedOK() {
	o := &outer{in: pair{1, 2}, n: 3}
	done := make(chan int)
	go func() { done <- o.all() }()
	a := o.incAll()
	b := o.in.sum()
	c := <-done
	v := outer{in: pair{4, 5}, n: 6}
	d := v.incAll()
	e := v.all()
	_, _, _, _, _ = a, b, c, d, e
}

//lean:system
func NilPanic() {
	m := map[int]*pair{1: {1, 2}}
	n := m[1].sum()
	n += m[2].first()
	_ = n
}

// NilFirstPanic: the copy of a nil pointer panics, and the method does not run.
//
//lean:system
func NilFirstPanic() {
	m := map[int]*probe{1: {period: 1}}
	p := m[1]
	n := p.getPeriod()
	p = m[3]
	n = p.getPeriod()
	_ = n
}

// hidden has only a field that the model does not have.
type hidden struct{ p *action }

func (h hidden) one() int { return 1 }

type holder struct {
	x hidden
	n int
}

// InnerNilPanic: Go goes through the nil pointer for the copy of x.
//
//lean:system
func InnerNilPanic() {
	m := map[int]*holder{1: {n: 1}}
	n := m[1].x.one()
	n += m[2].x.one()
	_ = n
}
