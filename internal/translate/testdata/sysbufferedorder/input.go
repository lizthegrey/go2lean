package sysbufferedorder

import (
	"context"
	"sync"
	"sync/atomic"
)

// Programs like those of sysbufferedorderreject with no data race that the
// result of a receive can hide (issue #1348): each one stays accepted.

// Ignored: two goroutines receive, and none uses the result.
//
//lean:system
func Ignored() {
	x := 0
	var mu sync.Mutex
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	go func() {
		mu.Lock()
		x++
		mu.Unlock()
		<-ch
		done <- 1
	}()
	<-ch
	mu.Lock()
	r := x
	mu.Unlock()
	<-done
	if r > 1 {
		panic("r")
	}
}

// Unbuffered: a pool with a channel with no buffer.
//
//lean:system
func Unbuffered() {
	sum := 0
	var mu sync.Mutex
	var wg sync.WaitGroup
	ch := make(chan int)
	for i := 0; i < 2; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for v := range ch {
				mu.Lock()
				sum += v
				mu.Unlock()
			}
		}()
	}
	ch <- 1
	ch <- 2
	close(ch)
	wg.Wait()
	if sum != 3 {
		panic("sum")
	}
}

// OneReceiver: only main receives from the channel with a buffer.
//
//lean:system
func OneReceiver() {
	x := 0
	ch := make(chan int, 2)
	go func() {
		x = 1
		ch <- 1
		ch <- 2
		close(ch)
	}()
	sum := 0
	for v := range ch {
		sum += v
	}
	if x != 1 || sum != 3 {
		panic("x")
	}
}

// NeverClosed: ok is always true, so it shows nothing.
//
//lean:system
func NeverClosed() {
	x := 0
	var mu sync.Mutex
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	go func() {
		mu.Lock()
		x = 1
		mu.Unlock()
		<-ch
		done <- 1
	}()
	r := 0
	if _, ok := <-ch; ok {
		mu.Lock()
		r = x
		mu.Unlock()
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// Atomic: the goroutines share only an atomic variable.
//
//lean:system
func Atomic() {
	var sum atomic.Int64
	var wg sync.WaitGroup
	ch := make(chan int64, 2)
	for i := 0; i < 2; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for v := range ch {
				sum.Add(v)
			}
		}()
	}
	ch <- 1
	ch <- 2
	close(ch)
	wg.Wait()
	if sum.Load() != 3 {
		panic("sum")
	}
}

func scale(factor *int, in <-chan int, out chan<- int, wg *sync.WaitGroup) {
	defer wg.Done()
	for v := range in {
		out <- v * *factor
	}
}

// BeforeGo: main writes the memory, and adds to the WaitGroup, only before
// the go statements, which put the writes before the reads. The goroutine
// that waits for the workers is not in a race with the Add.
//
//lean:system
func BeforeGo() {
	factor := 1
	factor = 3
	in := make(chan int, 2)
	out := make(chan int, 2)
	in <- 1
	in <- 2
	close(in)
	var wg sync.WaitGroup
	wg.Add(1)
	wg.Add(1)
	go scale(&factor, in, out, &wg)
	go scale(&factor, in, out, &wg)
	go func() {
		wg.Wait()
		close(out)
	}()
	sum := 0
	for v := range out {
		sum += v
	}
	if sum != 9 {
		panic("sum")
	}
}

// EachIteration: each iteration makes a channel, and one goroutine receives
// from it.
//
//lean:system
func EachIteration() {
	x := 0
	var mu sync.Mutex
	done := make(chan int)
	for i := 0; i < 2; i++ {
		ch := make(chan int, 1)
		go func() {
			v := <-ch
			mu.Lock()
			x += v
			mu.Unlock()
			done <- 1
		}()
		ch <- 1
	}
	<-done
	<-done
}

// OwnMemory: main and the goroutine each use their own memory.
//
//lean:system
func OwnMemory() {
	a, b := 0, 0
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	go func() {
		b = <-ch
		if b == 0 {
			panic("b")
		}
		done <- 1
	}()
	p := &a
	*p = <-ch
	<-done
	if *p == 0 {
		panic("a")
	}
}

type pair struct{ a, b int }

// Fields: main and the goroutine each use their own field of a struct.
//
//lean:system
func Fields() {
	p := &pair{}
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	go func() {
		p.b = <-ch
		done <- 1
	}()
	p.a = <-ch
	<-done
	if p.a == 0 {
		panic("a")
	}
}

// Before: main has received before the other goroutine starts.
//
//lean:system
func Before() {
	x := 0
	var mu sync.Mutex
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	if v := <-ch; v != 1 {
		panic("1")
	}
	go func() {
		if v := <-ch; v != 2 {
			panic("2")
		}
		mu.Lock()
		x++
		mu.Unlock()
		done <- 1
	}()
	mu.Lock()
	x++
	mu.Unlock()
	<-done
}

// Context: a Done channel has no buffer, and is not the channel of main.
//
//lean:system
func Context() {
	x := 0
	var mu sync.Mutex
	ctx, stop := context.WithCancel(context.Background())
	ch := make(chan int, 1)
	go func() {
		<-ctx.Done()
		mu.Lock()
		x++
		mu.Unlock()
		ch <- 1
	}()
	mu.Lock()
	x++
	mu.Unlock()
	stop()
	if v := <-ch; v != 1 {
		panic("1")
	}
}

type pipe struct{ in, out chan int }

// FieldVariables: each goroutine receives from the variable of the channel, and
// not from the field.
//
//lean:system
func FieldVariables() {
	x := 0
	in, out := make(chan int, 1), make(chan int, 1)
	p := &pipe{in: in, out: out}
	go func() {
		v := <-in
		x = v
		p.out <- v
	}()
	p.in <- 1
	v := <-out
	if v != x {
		panic("x")
	}
}
