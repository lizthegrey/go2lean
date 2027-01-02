// Package syscloseorder has programs with a send and a close of one channel in
// two goroutines, and a receive or a default case that shows more than Go orders.
// Go orders the send before the close in each one (issue #1378).
package syscloseorder

import "sync"

func work(jobs <-chan int, out chan<- int, wg *sync.WaitGroup) {
	defer wg.Done()
	for v := range jobs {
		if v == 2 {
			return
		}
		out <- v
	}
}

// Workers: a goroutine closes the results after the workers.
//
//lean:system
func Workers() {
	jobs := make(chan int, 2)
	out := make(chan int, 2)
	jobs <- 1
	jobs <- 2
	close(jobs)
	var wg sync.WaitGroup
	for i := 0; i < 2; i++ {
		wg.Add(1)
		go work(jobs, out, &wg)
	}
	go func() {
		wg.Wait()
		close(out)
	}()
	for range out {
	}
}

// AddTwo: one Add for two goroutines.
//
//lean:system
func AddTwo() {
	jobs := make(chan int, 2)
	out := make(chan int, 2)
	jobs <- 1
	jobs <- 2
	close(jobs)
	var wg sync.WaitGroup
	wg.Add(2)
	go work(jobs, out, &wg)
	go work(jobs, out, &wg)
	wg.Wait()
	close(out)
}

func send(out chan<- int) { out <- 1 }

// Helper: a function that the goroutine calls has the send.
//
//lean:system
func Helper() {
	jobs := make(chan int, 2)
	out := make(chan int, 1)
	jobs <- 1
	jobs <- 0
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		send(out)
		<-jobs
		wg.Done()
	}()
	v := <-jobs
	wg.Wait()
	if v == 0 {
		close(out)
	}
}

// Sender: the goroutine that sends closes the channel.
//
//lean:system
func Sender() {
	jobs := make(chan int, 2)
	out := make(chan int, 2)
	jobs <- 1
	jobs <- 2
	go func() {
		out <- 1
		<-jobs
		close(out)
	}()
	if v := <-jobs; v == 2 {
		for range out {
		}
	}
}

// BeforeGo: main sends before the go statement.
//
//lean:system
func BeforeGo() {
	jobs := make(chan int, 2)
	out := make(chan int, 1)
	done := make(chan int)
	jobs <- 1
	jobs <- 2
	out <- 1
	go func() {
		<-jobs
		close(out)
		done <- 1
	}()
	if v := <-jobs; v == 1 {
		<-out
	}
	<-done
}

// Unused: no receive shows that the send is over.
//
//lean:system
func Unused() {
	jobs := make(chan int, 1)
	out := make(chan int, 1)
	go func() {
		out <- 1
		jobs <- 1
	}()
	<-jobs
	close(out)
}

// Unbuffered: the default case of a channel with no buffer shows nothing, and the
// signal orders the close.
//
//lean:system
func Unbuffered() {
	other := make(chan int)
	out := make(chan int, 1)
	done := make(chan int)
	go func() {
		out <- 1
		done <- 1
	}()
	select {
	case <-other:
	default:
	}
	<-done
	close(out)
}
