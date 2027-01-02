// Package sysvaluerecvreject has the methods with a value receiver that stay errors.
package sysvaluerecvreject

import (
	"sync"
	"sync/atomic"
)

type box struct {
	mu sync.Mutex
	n  int
}

func (b box) get() int { return b.n }

type hits struct {
	in struct{ n atomic.Int64 }
}

func (h *hits) add() { h.in.n.Add(1) }

func (h hits) zero() int { return 0 }

type locked sync.Mutex

func (l locked) zero() int { return 0 }

//lean:system
func Locks() {
	b := &box{}
	b.get()
	h := &hits{}
	h.add()
	h.zero()
	var l locked
	l.zero()
}

type list []int

func (l list) set() { l[0] = 1 }

func (l list) first() int { return l[0] }

type lists struct {
	xs []int
	p  *int
}

func (l lists) first() int { return l.xs[0] }

type table map[int]int

func (t table) put(k int) { t[k] = 1 }

//lean:system
func Elements() {
	l := list{1}
	l.set()
	go l.first()
	l[0] = 2
	s := &lists{xs: []int{1}}
	s.first()
	t := table{}
	t.put(1)
	shared := list{1}
	go func() { shared = list{2} }()
	shared.first()
}

type pair struct{ a, b int }

func (p pair) plus(n int) int { return p.a + n }

type outer struct{ pair }

//lean:system
func Order() {
	p := &pair{}
	ch := make(chan int)
	n := p.plus(<-ch)
	m := p.plus(1) + p.a
	o := &outer{}
	k := o.plus(1)
	f := p.plus
	_, _, _, _ = n, m, k, f
	defer p.plus(1)
}

type count int

func (c *count) inc() { *c++ }

func (c count) get() int { return int(c) }

//lean:system
func Pointers() {
	c := count(1)
	c.inc()
	through(&c)
}

func through(p *count) {
	p.get()
}

type crate struct {
	m map[int]int
	n int
}

func (b crate) send(ch, start chan int) {
	<-start
	ch <- b.m[1]
}

func giveCrate(ch, start chan int) crate {
	b := crate{m: map[int]int{1: 1}}
	go b.send(ch, start)
	return b
}

// GivenMap panics in Go: the goroutine and b have one map.
//
//lean:system
func GivenMap() {
	ch, start := make(chan int), make(chan int)
	b := giveCrate(ch, start)
	b.m[1] = 7
	start <- 0
	n := <-ch
	if n == 7 {
		panic("the goroutine saw the write")
	}
}

func (l list) send(ch chan int) { ch <- l[0] }

func giveList(ch chan int) list {
	l := list{1}
	go l.send(ch)
	return l
}

// GivenSlice has a data race in Go.
//
//lean:system
func GivenSlice() {
	ch := make(chan int)
	l := giveList(ch)
	l[0] = 7
	n := <-ch
	_ = n
}

func (b *crate) inc() { b.n++ }

// write has a copy with its own n, and with the map of the caller.
func (b crate) write() int {
	b.inc()
	b.m[1] = 9
	return b.n
}

//lean:system
func SharedElements() {
	b := crate{m: map[int]int{1: 1}}
	n := b.write()
	_ = n
}

func chain(n int) pair {
	go chain(n).plus(1)
	return pair{n, n}
}

//lean:system
func Recursion() {
	p := chain(1)
	n := pair.plus(p, 1)
	_ = n
}

func (c count) plus(n int) int {
	if c == 10 {
		return 10
	}
	return n
}

func exchange(ch chan int) int {
	ch <- 0
	n := <-ch
	return n
}

// OrderCell can panic in Go, which can copy c after the call in the argument.
//
//lean:system
func OrderCell() {
	c := count(1)
	ch := make(chan int)
	go func() {
		<-ch
		c = 10
		ch <- 0
	}()
	n := c.plus(exchange(ch))
	if n == 10 {
		panic("the copy is after the call")
	}
}
