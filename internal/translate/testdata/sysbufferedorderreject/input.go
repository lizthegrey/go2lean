package sysbufferedorderreject

import (
	"sync"
	"sync/atomic"
)

// Programs with a data race in Go that no state of the model has (issue
// #1348): the value or the ok of a receive from a buffered channel shows that
// another goroutine has received, and Go does not order the two receives.

// Fifo: main receives 2, so the goroutine has received 1.
//
//lean:system
func Fifo() {
	x := 0
	ch := make(chan int, 2)
	done := make(chan int, 1)
	ch <- 1
	ch <- 2
	go func() {
		x = 1
		<-ch
		done <- 1
	}()
	v := <-ch
	r := 0
	if v == 2 {
		r = x
	} else {
		ch <- 3
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// OkFalse: the channel is empty, so the goroutine has received the value.
//
//lean:system
func OkFalse() {
	x := 0
	ch := make(chan int, 1)
	done := make(chan int, 1)
	ch <- 1
	close(ch)
	go func() {
		x = 1
		<-ch
		done <- 1
	}()
	_, ok := <-ch
	r := 0
	if !ok {
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// RangeEnd: the end of the range shows the same as !ok.
//
//lean:system
func RangeEnd() {
	x := 0
	ch := make(chan int, 1)
	done := make(chan int)
	ch <- 1
	close(ch)
	go func() {
		x = 1
		<-ch
		done <- 1
	}()
	n := 0
	for range ch {
		n++
	}
	r := 0
	if n == 0 {
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// SelectValue: the receive is a case of a select.
//
//lean:system
func SelectValue() {
	x := 0
	ch := make(chan int, 2)
	never := make(chan int)
	done := make(chan int)
	ch <- 1
	ch <- 2
	go func() {
		x = 1
		<-ch
		done <- 1
	}()
	r := 0
	select {
	case v := <-ch:
		if v == 2 {
			r = x
		}
	case <-never:
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// SelectOk: the ok of a case of a select.
//
//lean:system
func SelectOk() {
	x := 0
	ch := make(chan int, 1)
	never := make(chan int)
	done := make(chan int)
	ch <- 1
	close(ch)
	go func() {
		x = 1
		<-ch
		done <- 1
	}()
	r := 0
	select {
	case _, ok := <-ch:
		if !ok {
			r = x
		}
	case <-never:
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// Relay: a third goroutine gets the news from main, and reads x.
//
//lean:system
func Relay() {
	x := 0
	ch := make(chan int, 2)
	news := make(chan bool)
	done := make(chan int)
	ch <- 1
	ch <- 2
	go func() {
		x = 1
		<-ch
		done <- 1
	}()
	go func() {
		r := 0
		if n := <-news; n {
			r = x
		}
		if r > 1 {
			panic("r")
		}
		done <- 1
	}()
	v := <-ch
	news <- v == 2
	<-done
	<-done
}

func write(p *int, in <-chan int, done chan<- int) {
	*p = 1
	<-in
	done <- 1
}

func take(in <-chan int) int {
	v := <-in
	return v
}

// Calls: the receives are in functions, and the channel has other names.
//
//lean:system
func Calls() {
	x := 0
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	same := ch
	go write(&x, same, done)
	r := 0
	if v := take(ch); v == 2 {
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

type box struct {
	mu sync.Mutex
	in chan int
	x  int
}

// Field: the channel is in a field of a shared struct.
//
//lean:system
func Field() {
	b := &box{in: make(chan int, 2)}
	done := make(chan int)
	b.in <- 1
	b.in <- 2
	go func() {
		b.x = 1
		<-b.in
		done <- 1
	}()
	in := b.in
	v := <-in
	r := 0
	if v == 2 {
		r = b.x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// Assigned: the variable of the channel changes.
//
//lean:system
func Assigned() {
	x := 0
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	go write(&x, ch, done)
	var in chan int
	for i := 0; i < 1; i++ {
		in = ch
	}
	r := 0
	if v := <-in; v == 2 {
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// Loop: two goroutines of one go statement.
//
//lean:system
func Loop() {
	x := 0
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	for i := 0; i < 2; i++ {
		go func() {
			if i == 0 {
				x = 1
			}
			v := <-ch
			r := 0
			if i == 1 && v == 2 {
				r = x
			}
			done <- r
		}()
	}
	<-done
	<-done
}

// EarlyGoroutine: each iteration makes a channel, and the goroutine of an
// iteration has the channel of the iteration before it too.
//
//lean:system
func EarlyGoroutine() {
	x := 0
	done := make(chan int)
	var ch chan int
	for i := 0; i < 2; i++ {
		if i == 1 {
			go write(&x, ch, done)
		}
		if i == 0 {
			ch = make(chan int, 2)
			ch <- 1
			ch <- 2
			go func(in chan int) {
				r := 0
				if v := <-in; v == 2 {
					r = x
				}
				done <- r
			}(ch)
		}
	}
	<-done
	<-done
}

// StoreAfterGo: main writes x before its own receive, but after the go.
//
//lean:system
func StoreAfterGo() {
	x := 0
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	go func() {
		r := 0
		if v := <-ch; v == 2 {
			r = x
		}
		done <- r
	}()
	x = 1
	<-ch
	<-done
}

// AddWait: an Add and a Wait that Go does not order, which can panic.
//
//lean:system
func AddWait() {
	var wg sync.WaitGroup
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	go func() {
		wg.Add(1)
		<-ch
		wg.Done()
		done <- 1
	}()
	if v := <-ch; v == 2 {
		wg.Wait()
	}
	<-done
}

// share gives each goroutine the memory of the first iteration. Its result is
// nil before that, and no statement of the function says so.
func share(ch <-chan int, done chan<- int) (p *int) {
	for i := 0; i < 2; i++ {
		if i == 0 {
			n := 0
			p = &n
		}
		go func(q *int) {
			if i == 0 {
				*q = 1
			}
			v := <-ch
			r := 0
			if i == 1 && v == 2 {
				r = *q
			}
			done <- r
		}(p)
	}
	return p
}

// NamedResult: a named result keeps the memory for the next iteration.
//
//lean:system
func NamedResult() {
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	_ = share(ch, done)
	<-done
	<-done
}

// Kept: the loop makes the channel in its first iteration, and the
// goroutines of the two iterations receive from it.
//
//lean:system
func Kept() {
	x := 0
	done := make(chan int)
	var ch chan int
	for i := 0; i < 2; i++ {
		if i == 0 {
			ch = make(chan int, 2)
			ch <- 1
			ch <- 2
		}
		go func(in <-chan int) {
			if i == 0 {
				x = 1
			}
			v := <-in
			r := 0
			if i == 1 && v == 2 {
				r = x
			}
			done <- r
		}(ch)
	}
	<-done
	<-done
}

// NextIteration: the write is before the go statement in the code, and the
// one of the second iteration is after it.
//
//lean:system
func NextIteration() {
	x := 0
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	for i := 0; i < 2; i++ {
		x = i
		if i == 0 {
			go func() {
				v := <-ch
				r := 0
				if v == 2 {
					r = x
				}
				done <- r
			}()
		}
	}
	<-ch
	<-done
}

// again receives from the channel of its caller, or starts itself.
func again(p *int, in <-chan int, done chan<- int, n int) {
	if n > 0 {
		go again(p, in, done, n-1)
		*p = 1
		<-in
		return
	}
	r := 0
	if v := <-in; v == 2 {
		r = *p
	}
	done <- r
}

// Again: a function that starts itself.
//
//lean:system
func Again() {
	x := 0
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	go again(&x, ch, done, 1)
	<-done
}

// AtomicAndPlain: one of the two uses of x is atomic, and the other is not.
//
//lean:system
func AtomicAndPlain() {
	var x int64
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	go func() {
		atomic.AddInt64(&x, 1)
		<-ch
		done <- 1
	}()
	r := int64(0)
	if v := <-ch; v == 2 {
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// PoolWithLock has no data race: the rule does not look at locks.
//
//lean:system
func PoolWithLock() {
	sum := 0
	var mu sync.Mutex
	done := make(chan int)
	ch := make(chan int, 2)
	for i := 0; i < 2; i++ {
		go func() {
			for v := range ch {
				mu.Lock()
				sum += v
				mu.Unlock()
			}
			done <- 1
		}()
	}
	ch <- 1
	ch <- 2
	close(ch)
	<-done
	<-done
}

// AfterCondition: the error is at the receive, also after conditions with &&
// and || that the model has in one expression.
//
//lean:system
func AfterCondition() {
	x := 0
	a, b := 1, 2
	ch := make(chan int, 2)
	done := make(chan int)
	if a == 1 && b == 2 || a == 3 {
		ch <- 1
	}
	ch <- 2
	go func() {
		x = 1
		<-ch
		done <- 1
	}()
	r := 0
	v := <-ch
	if v == 2 {
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// AddVariable: the number of the Add is not a constant.
//
//lean:system
func AddVariable() {
	var wg sync.WaitGroup
	ch := make(chan int, 2)
	done := make(chan int)
	ch <- 1
	ch <- 2
	n := 0
	for i := 0; i < 1; i++ {
		n++
	}
	go func() {
		wg.Add(n)
		<-ch
		wg.Done()
		done <- 1
	}()
	if v := <-ch; v == 2 {
		wg.Wait()
	}
	<-done
}

type source struct{ in chan int }

// CloseField: the program closes the channel through a field.
//
//lean:system
func CloseField() {
	x := 0
	ch := make(chan int, 1)
	s := &source{in: ch}
	done := make(chan int)
	ch <- 1
	close(s.in)
	go func() {
		x = 1
		<-ch
		done <- 1
	}()
	r := 0
	if _, ok := <-ch; !ok {
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

type pipe struct{ in, out chan int }

// TwoFields has no data race: each channel has one receiver, but the program
// receives from the fields.
//
//lean:system
func TwoFields() {
	x := 0
	p := &pipe{in: make(chan int, 1), out: make(chan int, 1)}
	go func() {
		v := <-p.in
		x = v
		p.out <- v
	}()
	p.in <- 1
	v := <-p.out
	if v != x {
		panic("x")
	}
}
