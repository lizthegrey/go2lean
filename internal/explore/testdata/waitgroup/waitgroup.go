// Package waitgroup has a program for each rule of sync.WaitGroup (issues #933
// and #952). The end of the name says what the search must find: OK, Race (an
// Add in a race with a Wait) or Panic. In Go, the ones with Panic panic, and the
// ones with OK never do. For a Race, some schedule panics in Go, or the race
// detector reports the Add and the Wait.
package waitgroup

import "sync"

// The first Wait may not have returned at the second Add. In Go: "WaitGroup
// is reused before previous Wait has returned".
//
//lean:system
func ReuseRace() {
	var wg sync.WaitGroup
	done, c := make(chan int, 1), make(chan int, 1)
	wg.Add(1)
	go func() { wg.Wait(); done <- 1 }()
	for i := 0; i < 20; i++ { // gives the waiter time to wait
		c <- 1
		<-c
	}
	wg.Done()
	wg.Add(1)
	for i := 0; i < 20; i++ {
		c <- 1
		<-c
	}
	wg.Done()
	<-done
}

// The Add is not before the Wait.
//
//lean:system
func AddInGoroutineRace() {
	var wg sync.WaitGroup
	go func() { wg.Add(1); wg.Done() }()
	wg.Wait()
}

// One of the two Waits has returned, and the other one may not have.
//
//lean:system
func OneOfTwoWaitersRace() {
	var wg sync.WaitGroup
	done := make(chan int, 2)
	wg.Add(1)
	go func() { wg.Wait(); done <- 1 }()
	go func() { wg.Wait(); done <- 1 }()
	wg.Done()
	<-done
	wg.Add(1)
	wg.Done()
	<-done
}

// An Add(0) while the last Done releases the waiter.
//
//lean:system
func AddZeroRace() {
	var wg sync.WaitGroup
	done := make(chan int, 2)
	wg.Add(1)
	go func() { wg.Wait(); done <- 1 }()
	go func() { wg.Add(0); done <- 1 }()
	wg.Done()
	<-done
	<-done
}

type server struct {
	wg sync.WaitGroup
	n  int
}

func (s *server) start() {
	s.wg.Add(1)
	s.n++
	s.wg.Done()
}

//lean:system
func FieldRace() {
	s := server{}
	go s.start()
	s.wg.Wait()
}

//lean:system
func ReuseAfterWaitOK() {
	var wg sync.WaitGroup
	for i := 0; i < 3; i++ {
		wg.Add(1)
		go func() { wg.Done() }()
		wg.Wait()
	}
}

//lean:system
func BothWaitersOK() {
	var wg sync.WaitGroup
	done := make(chan int, 2)
	wg.Add(1)
	go func() { wg.Wait(); done <- 1 }()
	go func() { wg.Wait(); done <- 1 }()
	wg.Done()
	<-done
	<-done
	wg.Add(1)
	wg.Done()
	wg.Wait()
}

//lean:system
func AddWhilePositiveOK() {
	wg := new(sync.WaitGroup)
	wg.Add(1)
	go func() {
		wg.Add(1)
		go func() { wg.Done() }()
		wg.Done()
	}()
	wg.Wait()
}

// An Add of another WaitGroup does not touch the Wait.
//
//lean:system
func OtherWaitGroupOK() {
	var a, b sync.WaitGroup
	done := make(chan int, 1)
	a.Add(1)
	go func() { a.Wait(); done <- 1 }()
	b.Add(1)
	b.Done()
	a.Done()
	<-done
}

//lean:system
func WaitAtZeroOK() {
	wg := &sync.WaitGroup{}
	done := make(chan int)
	go func() { wg.Wait(); done <- 1 }()
	wg.Wait()
	<-done
	wg.Add(0)
}

//lean:system
func NegativePanic() {
	var wg sync.WaitGroup
	wg.Add(1)
	go func() { wg.Done(); wg.Done() }()
	wg.Wait()
}

// The counter is an int32: the first Add makes it negative.
//
//lean:system
func OverflowPanic() {
	var wg sync.WaitGroup
	wg.Add(1 << 31)
	wg.Add(-1 << 31)
	wg.Wait()
}

//lean:system
func LargestCounterOK() {
	var wg sync.WaitGroup
	wg.Add(1<<31 - 1)
	wg.Add(-(1<<31 - 1))
	wg.Wait()
}

// The counter is never 0 with the Add of the goroutine and the Wait both
// there, but that Add can be the first one, and nothing orders it before the
// Wait (issue #952). Go does not panic: the race detector reports it.
//
//lean:system
func FirstAddRace() {
	var wg sync.WaitGroup
	sig := make(chan int, 1)
	go func() { wg.Add(1); sig <- 1; wg.Done() }()
	wg.Add(1)
	go func() { <-sig; wg.Done() }()
	wg.Wait()
}

// Main knows that one of the two Adds has run, and not the other one.
//
//lean:system
func OneOfTwoAddsRace() {
	var wg sync.WaitGroup
	a, b := make(chan int, 1), make(chan int, 1)
	go func() { wg.Add(1); a <- 1; wg.Done() }()
	go func() { wg.Add(1); b <- 1; <-a; wg.Done() }()
	<-b
	wg.Wait()
}

// The same in the second use of the WaitGroup.
//
//lean:system
func SecondUseRace() {
	var wg sync.WaitGroup
	wg.Add(1)
	wg.Done()
	wg.Wait()
	sig := make(chan int, 1)
	go func() { wg.Add(1); sig <- 1; wg.Done() }()
	wg.Add(1)
	go func() { <-sig; wg.Done() }()
	wg.Wait()
}

func (s *server) signal(sig chan int) {
	s.wg.Add(2)
	sig <- 1
	s.wg.Add(-2)
}

//lean:system
func FirstAddFieldRace() {
	s := server{}
	sig := make(chan int, 1)
	go s.signal(sig)
	s.wg.Add(1)
	go func() { <-sig; s.wg.Done() }()
	s.wg.Wait()
}

// The Wait comes after both Adds. The second Add of the first goroutine is
// never the first one.
//
//lean:system
func BothAddsSeenOK() {
	var wg sync.WaitGroup
	sig := make(chan int, 2)
	go func() { wg.Add(1); sig <- 1; wg.Add(1); wg.Done(); wg.Done() }()
	go func() { wg.Add(1); sig <- 1; wg.Done() }()
	<-sig
	<-sig
	wg.Wait()
}

// As FirstAddRace, but with an Add(0): the race detector looks only at an Add
// of a positive number, and Go cannot panic, as the Add(0) is before the Done.
//
//lean:system
func FirstAddZeroOK() {
	var wg sync.WaitGroup
	sig := make(chan int, 1)
	go func() { wg.Add(0); sig <- 1 }()
	wg.Add(1)
	go func() { <-sig; wg.Done() }()
	wg.Wait()
}

// The counter is 1 or more when the goroutine starts, and main adds again.
//
//lean:system
func AddAgainOK() {
	var wg sync.WaitGroup
	wg.Add(1)
	go func() { wg.Add(1); wg.Done(); wg.Done() }()
	wg.Add(1)
	go func() { wg.Done() }()
	wg.Wait()
}

// The first Add of b says nothing about the Add of a.
//
//lean:system
func FirstAddOfOtherOK() {
	var a, b sync.WaitGroup
	a.Add(1)
	go func() { a.Add(1); a.Done(); a.Done() }()
	b.Add(1)
	b.Done()
	a.Wait()
}
