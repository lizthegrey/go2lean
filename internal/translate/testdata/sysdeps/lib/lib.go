// Package lib has functions that the concurrent programs of other packages call.
package lib

import (
	"sync"

	"example.com/sysdeps/lib/deep"
)

type Kind string

const (
	Service Kind = "service"
	Job     Kind = "job"
)

// Task has a field that the concurrent programs do not have.
type Task struct {
	Kind  Kind
	Ports []int
	Probe *Probe
	runs  int
}

type Probe struct{ Period int }

func (t *Task) GetKind() Kind {
	if t.Kind != "" {
		return t.Kind
	}
	if len(t.Ports) > 0 {
		return Service
	}
	return Job
}

func (t *Task) Policy() string {
	if t.GetKind() == Service {
		return "Always"
	}
	return "Never"
}

// Ran has no lock.
func (t *Task) Ran() { t.runs++ }

type Counter struct {
	mu sync.Mutex
	n  int
}

//lean:ensures true
func (c *Counter) Add(n int) int {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.n += n
	return c.n
}

// Send starts a goroutine.
func Send(ch chan int, n int) {
	go func() { ch <- deep.Twice(n) + deep.Limit }()
}

var total int

func Total() int { return total }

func SetTotal(n int) { total = n }

func Name() string { return name }

var name = "lib"

func Loop(n int) int {
	if n == 0 {
		return 0
	}
	return Loop(n-1) + 1
}

func (p Probe) Get() int { return p.Period }

// Next adds 1, and wraps as its type does.
func Next[T int | int8](n T) T { return n + 1 }

// Inner is embedded in Outer.
type Inner struct{ N int }

type Outer struct{ Inner }

func (o *Outer) Inc() { o.N++ }

func Store(p *int) { *p = total }

func Variadic(ns ...int) int { return len(ns) }

// Move is right only for two places.
//
//lean:ensures *b == 0
func Move(a, b *int) {
	*a = *b
	*b = 0
}

// Wait can wait forever.
//
//lean:may_block
//lean:ensures true
func Wait(n int) {
	for n > 0 {
	}
}

// Twice breaks the contract of Move.
func Twice() {
	n := 1
	Move(&n, &n)
}
