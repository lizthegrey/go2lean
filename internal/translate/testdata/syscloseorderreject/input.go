// Package syscloseorderreject has programs with a send and a close of one
// channel in two goroutines that Go does not order, or that go2lean does not know
// the order of, and a receive or a default case that can show that the send is
// over (issue #1378).
package syscloseorderreject

import (
	"sync"
	"sync/atomic"
)

// Value: 0 shows that the goroutine has received 1, so it has sent on out.
//
//lean:system
func Value() {
	jobs := make(chan int, 2)
	out := make(chan int, 1)
	done := make(chan int, 1)
	jobs <- 1
	jobs <- 0
	go func() {
		out <- 1
		<-jobs
		done <- 1
	}()
	if v := <-jobs; v == 0 {
		close(out)
	}
	<-done
}

// Ok: the channel is closed, and ok shows that it is empty.
//
//lean:system
func Ok() {
	jobs := make(chan int, 1)
	out := make(chan int, 1)
	done := make(chan int, 1)
	jobs <- 1
	close(jobs)
	go func() {
		out <- 1
		<-jobs
		done <- 1
	}()
	if _, ok := <-jobs; !ok {
		close(out)
	}
	<-done
}

// Select: the send is a case of a select.
//
//lean:system
func Select() {
	jobs := make(chan int, 2)
	out := make(chan int, 1)
	other := make(chan int)
	done := make(chan int, 1)
	jobs <- 1
	jobs <- 0
	go func() {
		select {
		case out <- 1:
		case <-other:
		}
		<-jobs
		done <- 1
	}()
	if v := <-jobs; v == 0 {
		close(out)
	}
	<-done
}

// Default: the default case shows that the goroutine has sent on full, and so on
// out.
//
//lean:system
func Default() {
	full := make(chan int, 1)
	out := make(chan int, 1)
	go func() {
		out <- 1
		full <- 1
	}()
	select {
	case full <- 2:
	default:
		close(out)
	}
}

// DoneFirst: the goroutine sends after its Done.
//
//lean:system
func DoneFirst() {
	jobs := make(chan int, 2)
	out := make(chan int, 1)
	done := make(chan int, 1)
	jobs <- 1
	jobs <- 0
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		wg.Done()
		out <- 1
		<-jobs
		done <- 1
	}()
	wg.Wait()
	if v := <-jobs; v == 0 {
		close(out)
	}
	<-done
}

// NoDone: the Wait is for another goroutine.
//
//lean:system
func NoDone() {
	jobs := make(chan int, 2)
	out := make(chan int, 1)
	done := make(chan int, 1)
	jobs <- 1
	jobs <- 0
	var wg sync.WaitGroup
	wg.Add(1)
	go func() { wg.Done() }()
	go func() {
		out <- 1
		<-jobs
		done <- 1
	}()
	wg.Wait()
	if v := <-jobs; v == 0 {
		close(out)
	}
	<-done
}

// MaybeWait: the Wait does not always run.
//
//lean:system
func MaybeWait() {
	jobs := make(chan int, 2)
	out := make(chan int, 1)
	done := make(chan int, 1)
	jobs <- 1
	jobs <- 0
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		out <- 1
		<-jobs
		done <- 1
	}()
	v := <-jobs
	if v == 1 {
		wg.Wait()
	}
	if v == 0 {
		close(out)
	}
	<-done
}

// TwoDone: the first goroutine calls Done for the second one, which waits
// forever before its own.
//
//lean:system
func TwoDone() {
	jobs := make(chan int, 2)
	out := make(chan int, 1)
	never := make(chan int)
	jobs <- 1
	jobs <- 0
	var wg sync.WaitGroup
	wg.Add(1)
	wg.Add(1)
	go func() {
		wg.Done()
		wg.Done()
	}()
	go func() {
		out <- 1
		<-jobs
		<-never
		wg.Done()
	}()
	wg.Wait()
	if v := <-jobs; v == 0 {
		close(out)
	}
}

// NoOwnAdd: three goroutines, and an Add for two.
//
//lean:system
func NoOwnAdd() {
	jobs := make(chan int, 2)
	out := make(chan int, 1)
	never := make(chan int)
	jobs <- 1
	jobs <- 0
	var wg sync.WaitGroup
	wg.Add(2)
	go func() { wg.Done() }()
	go func() { wg.Done() }()
	go func() {
		out <- 1
		<-jobs
		<-never
		wg.Done()
	}()
	wg.Wait()
	if v := <-jobs; v == 0 {
		close(out)
	}
}

// Countdown is right in Go: the atomic operations order the two. go2lean does
// not know this order.
//
//lean:system
func Countdown() {
	jobs := make(chan int, 2)
	out := make(chan int, 2)
	jobs <- 1
	jobs <- 2
	close(jobs)
	var left atomic.Int64
	left.Store(2)
	for i := 0; i < 2; i++ {
		go func() {
			for v := range jobs {
				out <- v
			}
			if left.Add(-1) == 0 {
				close(out)
			}
		}()
	}
	for range out {
	}
}

// EachWait: each iteration has its own WaitGroup, and the first one goes on
// before its Wait.
//
//lean:system
func EachWait() {
	jobs := make(chan int, 3)
	out := make(chan int, 2)
	jobs <- 1
	jobs <- 1
	jobs <- 0
	for i := 0; i < 2; i++ {
		var wg sync.WaitGroup
		wg.Add(1)
		go func() {
			out <- 1
			<-jobs
			wg.Done()
		}()
		if i == 0 {
			continue
		}
		wg.Wait()
		if v := <-jobs; v == 0 {
			close(out)
		}
	}
}

// MaybeAdd: the Add of the second goroutine does not always run.
//
//lean:system
func MaybeAdd() {
	jobs := make(chan int, 2)
	out := make(chan int, 1)
	never := make(chan int)
	jobs <- 1
	jobs <- 0
	more := false
	var wg sync.WaitGroup
	wg.Add(1)
	go func() { wg.Done() }()
	if more {
		wg.Add(1)
	}
	go func() {
		out <- 1
		<-jobs
		<-never
		wg.Done()
	}()
	wg.Wait()
	if v := <-jobs; v == 0 {
		close(out)
	}
}

// MinusTwo: one goroutine takes 2 from the counter.
//
//lean:system
func MinusTwo() {
	jobs := make(chan int, 2)
	out := make(chan int, 1)
	never := make(chan int)
	jobs <- 1
	jobs <- 0
	var wg sync.WaitGroup
	wg.Add(2)
	go func() { wg.Add(-2) }()
	go func() {
		out <- 1
		<-jobs
		<-never
		wg.Done()
	}()
	wg.Wait()
	if v := <-jobs; v == 0 {
		close(out)
	}
}

func doneTwice(wg *sync.WaitGroup) {
	wg.Done()
	wg.Done()
}

// CalledDone: one goroutine calls Done two times, in a function that it calls.
//
//lean:system
func CalledDone() {
	jobs := make(chan int, 2)
	out := make(chan int, 1)
	never := make(chan int)
	jobs <- 1
	jobs <- 0
	var wg sync.WaitGroup
	wg.Add(1)
	go func() { doneTwice(&wg) }()
	wg.Add(1)
	go func() {
		out <- 1
		<-jobs
		<-never
		wg.Done()
	}()
	wg.Wait()
	if v := <-jobs; v == 0 {
		close(out)
	}
}
