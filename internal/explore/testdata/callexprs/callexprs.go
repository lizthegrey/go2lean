// Package callexprs has calls of the functions of the package in expressions.
// The end of the name says what Go does, and what the search must find: a
// program with OK panics if a value is not the one of Go.
package callexprs

import (
	"sync"
	"sync/atomic"
)

// tick counts the calls: its result is the number of the call.
func tick(n *atomic.Int64) int64 {
	return n.Add(1)
}

func add(a, b int64) int64 { return a + b }

func list(a, b int64) []int64 {
	xs := []int64{a, b}
	return xs
}

func handle(n *atomic.Int64) *atomic.Int64 { return n }

type pair struct{ a, b int64 }

func swapped(p pair) pair { return pair{a: p.b, b: p.a} }

// Go makes the calls from left to right, and the inner one first.
//
//lean:system
func OrderOK() {
	var n atomic.Int64
	if d := tick(&n) - 10*tick(&n); d != -19 {
		panic("two operands")
	}
	if x := add(tick(&n), 10*add(tick(&n), 100*tick(&n))); x != 3+40+5000 {
		panic("the arguments")
	}
	p := pair{b: tick(&n), a: tick(&n)}
	if p.b != 6 || p.a != 7 {
		panic("a literal")
	}
	if xs := []int64{tick(&n), tick(&n)}; xs[0] != 8 || xs[1] != 9 {
		panic("a list")
	}
	if n.Load() != 9 {
		panic("the number of the calls")
	}
}

// The right side of && and || runs only if Go needs it.
//
//lean:system
func ShortOK() {
	var n atomic.Int64
	if tick(&n) == 2 && tick(&n) == 2 {
		panic("&&")
	}
	if n.Load() != 1 {
		panic("the right side of && ran")
	}
	if tick(&n) != 2 || !(tick(&n) == 3 || tick(&n) == 4) {
		panic("||")
	}
	if n.Load() != 3 {
		panic("the right side of || ran")
	}
}

// The condition of a loop runs before each iteration, also after a continue.
// The value of a range runs once.
//
//lean:system
func LoopOK() {
	var n, m atomic.Int64
	for tick(&n) < 4 {
		if n.Load() == 2 {
			continue
		}
		m.Add(1)
	}
	if n.Load() != 4 || m.Load() != 2 {
		panic("the condition")
	}
	sum := int64(0)
	for range tick(&n) - 3 {
		sum++
	}
	for _, v := range list(tick(&n), tick(&n)) {
		sum += v
	}
	if sum != 2+6+7 || n.Load() != 7 {
		panic("a range")
	}
}

// Places where an expression can be.
//
//lean:system
func PlacesOK() {
	var n atomic.Int64
	xs := []int64{0, 0, 0, 0}
	m := map[int64]int64{}
	xs[tick(&n)] = tick(&n)
	m[tick(&n)] = tick(&n)
	if xs[1] != 2 || m[3] != 4 || m[add(1, 2)] != 4 {
		panic("an index")
	}
	if v, ok := m[add(1, 2)]; !ok || v != 4 {
		panic("v, ok")
	}
	xs = append(xs, tick(&n), tick(&n))
	if len(xs) != 6 || xs[4] != 5 || xs[5] != 6 || len(list(1, 2)) != 2 || list(3, 4)[1] != 4 {
		panic("a slice")
	}
	if handle(&n).Add(tick(&n)) != 14 || swapped(pair{1, 2}).a != 2 {
		panic("a method and a field")
	}
	x := int64(1)
	x += add(x, 1)
	if x != 3 || -add(1, 1) != -2 {
		panic("+= and -")
	}
	ch := make(chan int64, 2)
	ch <- tick(&n)
	select {
	case ch <- add(tick(&n), 1):
	default:
		panic("the buffer has room")
	}
	if a, b := <-ch, <-ch; a != 15 || b != 17 {
		panic("a send")
	}
}

// Go computes the argument of go and defer at once.
//
//lean:system
func GoAndDeferOK() {
	var n atomic.Int64
	ch := make(chan int64, 1)
	go func(v int64) {
		ch <- v
	}(tick(&n))
	n.Add(10)
	if v := <-ch; v != 1 {
		panic("the argument of go")
	}
	check(&n)
	if n.Load() != 24 {
		panic("the argument of defer")
	}
}

func check(n *atomic.Int64) {
	defer n.Add(tick(n))
	n.Store(12)
}

func locked(mu *sync.Mutex, c *int) int {
	mu.Lock()
	v := *c
	*c = v + 1
	mu.Unlock()
	return v
}

func unlocked(c *int) int {
	v := *c
	*c = v + 1
	return v
}

//lean:system
func LockedOK() {
	var mu sync.Mutex
	c := 0
	done := make(chan int, 1)
	go func() {
		done <- locked(&mu, &c) + 1
	}()
	if locked(&mu, &c) > 1 {
		panic("too many calls")
	}
	if v := <-done; v > 2 {
		panic("too many calls")
	}
}

//lean:system
func UnlockedRace() {
	c := 0
	done := make(chan int, 1)
	go func() {
		done <- unlocked(&c) + 1
	}()
	if unlocked(&c) > 5 {
		panic("too large")
	}
	<-done
}

func wait(ch chan int) int {
	v := <-ch
	return v
}

//lean:system
func WaitDeadlock() {
	ch := make(chan int)
	if wait(ch) == 1 {
		panic("no value")
	}
}

//lean:system
func ElementPanic() {
	if list(1, 2)[add(1, 1)] == 0 {
		return
	}
}

func receive(ch chan int) int {
	v := <-ch
	return v
}

// The size of a map is computed, and waits.
//
//lean:system
func MapSizeDeadlock() {
	ch := make(chan int)
	m := make(map[int]int, receive(ch))
	_ = m
}
