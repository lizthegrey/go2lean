// Package input has calls in expressions that the model does not have, and
// statements where Go does not say if the call is first.
package input

import (
	"context"
	"sync/atomic"
)

type box struct {
	n atomic.Int64
	c int
}

func two() (int, int) { return 1, 2 }

func add(a, b int) int { return a + b }

func same(b *box) *box { return b }

func get(b *box) int {
	return b.c
}

func handle(n *atomic.Int64) *atomic.Int64 { return n }

func done(ctx context.Context) <-chan struct{} { return ctx.Done() }

func sum(xs []int) int { return xs[0] }

// f(g()) with the results of g as the arguments.
//
//lean:system
func Tuple() {
	x := add(two())
	_ = x
}

//lean:system
func Pointers() {
	b := &box{}
	x := get(same(b))
	same(b).c = 1
	if same(b) == b {
		return
	}
	_ = x
}

//lean:system
func Read() {
	b := &box{}
	x := b.c + get(b)
	y := add(b.c, get(b))
	b.c += get(b)
	z := handle(&b.n).Add(int64(b.c))
	_, _, _ = x, y, z
}

//lean:system
func Index() {
	b := &box{}
	xs := []int{1}
	i := 5
	x := xs[i] + get(b)
	y := add(get(b), xs[i])
	xs[i] += get(b)
	z := handle(&b.n).Load() + int64(xs[i])
	_, _, _ = x, y, z
}

// The two channels are the same one in Go.
//
//lean:system
func Done() {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	if done(ctx) == ctx.Done() {
		return
	}
}

//lean:system
func SharedSlice() {
	xs := []int{1}
	ch := make(chan int, 1)
	go func() {
		xs[0] = 2
		ch <- 1
	}()
	if sum(xs) == 1 {
		<-ch
	}
}
