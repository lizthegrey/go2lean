// Package lib has functions that the concurrent programs of otherpkg call.
package lib

import (
	"sync"
	"sync/atomic"
	"time"

	"github.com/kitproj/go2lean/internal/diff/testdata/otherpkg/lib/deep"
)

const Limit = 2

type Kind string

const (
	Service Kind = "service"
	Job     Kind = "job"
)

type Task struct {
	Kind  Kind
	Ports []int
	runs  int
}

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

func (t *Task) Runs() int { return t.runs }

type Box struct {
	mu   sync.Mutex
	n    int
	open atomic.Bool
}

func (b *Box) Add(n int) int {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.n += n
	return b.n
}

// Leak does not unlock the box for a negative n.
func (b *Box) Leak(n int) {
	b.mu.Lock()
	if n < 0 {
		return
	}
	b.mu.Unlock()
}

func (b *Box) Open() bool { return b.open.CompareAndSwap(false, true) }

// Both locks a and then b.
func Both(a, b *Box) {
	a.mu.Lock()
	time.Sleep(time.Millisecond)
	b.mu.Lock()
	b.mu.Unlock()
	a.mu.Unlock()
}

// Start sends from a goroutine.
func Start(ch chan int) {
	go func() { ch <- 1 }()
	go deep.Start(ch)
}

func Check(n int) {
	if n > Limit {
		panic("too many")
	}
}

// Deep uses a type of the package deep with the names of Box.
func Deep() int {
	b := &deep.Box{N: 1}
	b.Add(2)
	x, y := deep.Swap(b.N, 5)
	return x*100 + y
}

// After sets the value after a time.
func After(ch chan int) *time.Timer {
	return time.AfterFunc(time.Microsecond, func() { ch <- 7 })
}

func Sum(xs []int) int {
	sum := 0
	for _, x := range xs {
		sum += x
	}
	return sum
}
