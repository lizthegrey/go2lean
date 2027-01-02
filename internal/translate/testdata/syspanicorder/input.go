// Package input has an index that can be out of range next to an operation
// that changes something or can wait, with no order in Go (issue #1225).
package input

import (
	"context"
	"sync/atomic"
)

func next(ch chan int) int {
	v := <-ch
	return v
}

//lean:system
func Add() {
	var n atomic.Int64
	xs := []int64{1}
	i := 5
	x := xs[i] + n.Add(1)
	y := n.Swap(2) + xs[i]
	_, _ = x, y
}

//lean:system
func Receive() {
	ch := make(chan int, 1)
	xs := []int{1}
	i := 5
	x, y := xs[i], <-ch
	x, y = next(ch), xs[i]
	_, _ = x, y
}

func Load(ch chan int) int {
	v := <-ch
	return v
}

// The name of a function says nothing about what it does.
//
//lean:system
func Named() {
	ch := make(chan int, 1)
	xs := []int{1}
	i := 5
	x, y := Load(ch), xs[i]
	_, _ = x, y
}

//lean:system
func Target() {
	var n atomic.Int64
	xs := []int64{1}
	at := []int{1}
	i := 5
	xs[at[i]] = n.Add(1)
	xs[i] += n.Add(1)
}

//lean:system
func Array() {
	var n atomic.Int64
	xs := [2]int64{1}
	i := 5
	x := xs[i] + n.Add(1)
	_ = x
}

//lean:system
func Slice() {
	xs := []int{1}
	i := 5
	n := 0
	ch := make(chan int, 1)
	n, xs = <-ch, xs[:i]
	_ = n
}

//lean:system
func Send() {
	var n atomic.Int64
	ch := make(chan int64, 1)
	xs := []int64{1}
	i := 5
	select {
	case ch <- xs[i] * n.Add(1):
	default:
	}
}

// The new context is a change, and the key can be out of range.
//
//lean:system
func NewContext() {
	bg := context.Background()
	m := map[int]context.Context{}
	keys := []int{1}
	i := 5
	var cancel context.CancelFunc
	m[keys[i]], cancel = context.WithCancel(bg)
	cancel()
}

// Accepted: these are not in the errors.
//
//lean:system
func Accepted() {
	var n atomic.Int64
	ctx := context.Background()
	xs := []int64{1}
	m := map[int]int64{}
	i := 5
	a := xs[i] + n.Load()
	b := xs[n.Add(1)]
	c := m[i] + n.Add(1)
	d := xs[i] > 0 && ctx.Err() == nil
	e := [2]int64{1}
	f := e[1] + n.Add(1)
	xs[i] = n.Add(xs[i])
	_, _, _, _, _ = a, b, c, d, f
}
