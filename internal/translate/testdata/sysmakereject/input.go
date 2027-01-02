// Package input has comparisons of locks, and sizes of make that the model
// does not have, in a concurrent program.
package input

import (
	"sync"
	"sync/atomic"
)

//lean:system
func Locks() {
	var a, b sync.Mutex
	var c, d sync.WaitGroup
	var e, f sync.RWMutex
	if a == b || c != d || e == f {
		return
	}
}

//lean:system
func More() {
	var a, b atomic.Int64
	var c, d [2]sync.Mutex
	if a == b || c == d {
		return
	}
}

func rd(ch chan int) int {
	v := <-ch
	return v
}

//lean:system
func Sizes() {
	ch := make(chan int)
	n := -1
	a := make(map[int]int, rd(ch))
	b := make([]int, 0, rd(ch))
	c := make([]int, 0, n)
	d := make([]int, 3, n)
	xs := []int{1}
	e := make([]int, 2, len(xs))
	_, _, _, _, _ = a, b, c, d, e
}

// Go panics: the size is out of range.
//
//lean:system
func Huge() {
	a := make([]int, 0, 1<<62)
	b := make([]int, 1<<40)
	c := make(chan int, 1<<62)
	d := make([]int, 0, 65537)
	_, _, _, _ = a, b, c, d
}

// Accepted: these are not in the errors.
//
//lean:system
func Accepted() {
	xs := []int{1}
	n := 2
	p := new(sync.Mutex)
	q := p
	a := make(map[int]int, len(xs))
	b := make([]int, 0, len(xs))
	c := make([]int, 1, 4)
	d := make(map[int]int, n)
	same := p == q
	f := make([]int, 0, 65536)
	g := make(map[int]int, 1<<62)
	h := make([]int, 0, 1e3)
	_, _, _, _, _, _, _, _ = a, b, c, d, same, f, g, h
}
