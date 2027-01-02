// Package timers has concurrent programs that wait for a time (#710). The end of a
// name is what the program does.
package timers

import (
	"context"
	"sync"
	"sync/atomic"
	"time"
)

const short = 100 * time.Microsecond

func work(d time.Duration, done chan int) {
	time.Sleep(d)
	done <- 1
}

// TimeoutOK can end with each of the two values of late.
//
//lean:system
func TimeoutOK() {
	done := make(chan int, 1)
	go work(short, done)
	late := false
	select {
	case <-done:
	case <-time.After(short):
		late = true
	}
	_ = late
}

// TimeoutPanic panics only if the time is over first.
//
//lean:system
func TimeoutPanic() {
	done := make(chan int, 1)
	go work(10*short, done)
	select {
	case <-done:
	case <-time.After(short):
		panic("too late")
	}
}

// OrderPanic waits longer for one goroutine than for the other one. The model has
// no time, so it also has the other order.
//
//lean:system
func OrderPanic() {
	c := make(chan int, 2)
	go func() {
		time.Sleep(20 * short)
		c <- 1
	}()
	go func() {
		time.Sleep(short)
		c <- 2
	}()
	if first := <-c; first == 2 {
		panic("the short wait is first")
	}
}

// SleepRace uses a wait as if it gave an order.
//
//lean:system
func SleepRace() {
	n := 0
	go func() { n = 1 }()
	time.Sleep(10 * short)
	n++
}

// AfterRace is the same with time.After.
//
//lean:system
func AfterRace() {
	n := 0
	go func() { n = 1 }()
	<-time.After(10 * short)
	n++
}

// WaitOK has each goroutine in a wait for a time at once: that is no deadlock.
//
//lean:system
func WaitOK() {
	var wg sync.WaitGroup
	wg.Add(2)
	for range 2 {
		go func() {
			defer wg.Done()
			<-time.After(short)
			time.Sleep(-1)
			time.Sleep(0)
		}()
	}
	<-time.After(short)
	wg.Wait()
}

// AfterDeadlock waits, and then for something that never comes.
//
//lean:system
func AfterDeadlock() {
	c := make(chan int)
	select {
	case <-c:
	case <-time.After(short):
	}
	time.Sleep(short)
	<-c
}

func poll(ctx context.Context, period time.Duration, done chan int) {
	for {
		select {
		case <-ctx.Done():
			done <- 1
			return
		case <-time.After(period):
		}
	}
}

// PollOK waits again and again until main cancels.
//
//lean:system
func PollOK() {
	ctx, cancel := context.WithCancel(context.Background())
	done := make(chan int)
	go poll(ctx, short, done)
	time.Sleep(3 * short)
	cancel()
	<-done
}

type config struct {
	mu sync.Mutex
	d  time.Duration
}

func (c *config) next() time.Duration {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.d += time.Microsecond
	return c.d
}

// DurationOK has durations that the program computes.
//
//lean:system
func DurationOK() {
	c := &config{d: short}
	done := make(chan int)
	go func() {
		time.Sleep(c.next())
		done <- 1
	}()
	<-time.After(c.next())
	select {
	case <-done:
	case <-time.After(c.next()):
		<-done
	}
	if c.d != short+3*time.Microsecond && c.d != short+2*time.Microsecond {
		panic("calls")
	}
}

// DurationRace reads the duration with no lock.
//
//lean:system
func DurationRace() {
	c := &config{d: short}
	done := make(chan int)
	go func() {
		c.d = 2 * short
		done <- 1
	}()
	time.Sleep(c.d)
	<-done
}

// IndexPanic computes the duration before the wait.
//
//lean:system
func IndexPanic() {
	ds := []time.Duration{short}
	i := len(ds)
	time.Sleep(ds[i])
}

// BackgroundOK ends while a goroutine waits again and again for ever.
//
//lean:system
func BackgroundOK() {
	done := make(chan int)
	go func() {
		for {
			time.Sleep(short)
		}
	}()
	go work(short, done)
	<-done
}

// DeferOK waits at the return, with the duration of the defer statement, and
// before the older Unlock.
//
//lean:system
func DeferOK() {
	var mu sync.Mutex
	n := 0
	done := make(chan int)
	go func() {
		mu.Lock()
		defer mu.Unlock()
		d := short
		defer time.Sleep(d)
		n++
		d = -1
		_ = d
		done <- 1
	}()
	<-done
	mu.Lock()
	n++
	mu.Unlock()
}

// DeferRace reads the duration at the defer statement, and not at the return.
//
//lean:system
func DeferRace() {
	c := &config{d: short}
	done := make(chan int)
	go func() {
		c.d = 2 * short
		done <- 1
	}()
	defer time.Sleep(c.d)
	<-done
}

// FireOK waits for the function of a timer.
//
//lean:system
func FireOK() {
	done := make(chan int)
	n := 0
	time.AfterFunc(short, func() {
		n++
		done <- 1
	})
	<-done
	n++
	if n != 2 {
		panic("n")
	}
}

// StopOK stops a timer before or after it fires: main ends with each of the two.
//
//lean:system
func StopOK() {
	var fired atomic.Int64
	t := time.AfterFunc(short, func() { fired.Add(1) })
	time.Sleep(short)
	t.Stop()
	t.Stop()
	n := fired.Load()
	_ = n
}

// StopDeadlock waits for a timer that it stops, if it does not fire first.
//
//lean:system
func StopDeadlock() {
	done := make(chan int)
	t := time.AfterFunc(10000*short, func() { done <- 1 })
	t.Stop()
	<-done
}

// StopRace uses a variable of the function after a Stop, which does not wait for
// a function that has started.
//
//lean:system
func StopRace() {
	n := 0
	t := time.AfterFunc(short, func() { n++ })
	time.Sleep(10 * short)
	t.Stop()
	n++
}

// ResetOK starts the function again after it has run.
//
//lean:system
func ResetOK() {
	done := make(chan int)
	n := 0
	t := time.AfterFunc(short, func() {
		n++
		done <- 1
	})
	<-done
	n++
	t.Reset(short)
	<-done
	if n != 3 {
		panic("n")
	}
}

// ResetStoppedOK sets a timer that was stopped.
//
//lean:system
func ResetStoppedOK() {
	done := make(chan int, 2)
	t := time.AfterFunc(10000*short, func() { done <- 1 })
	t.Stop()
	t.Reset(short)
	<-done
	t.Stop()
}

// OverlapRace has two runs of the function at once: a Reset does not wait for the
// first one.
//
//lean:system
func OverlapRace() {
	done := make(chan int, 2)
	n := 0
	t := time.AfterFunc(0, func() {
		n++
		done <- 1
	})
	time.Sleep(10 * short)
	t.Reset(0)
	<-done
	<-done
}

// OnePanic fires one time for two calls of Reset, or two times.
//
//lean:system
func OnePanic() {
	var fired atomic.Int64
	t := time.AfterFunc(0, func() {
		if fired.Add(1) == 2 {
			panic("two")
		}
	})
	time.Sleep(5 * short)
	t.Reset(0)
	time.Sleep(20 * short)
}

type job struct {
	mu    sync.Mutex
	phase int // 0 is running, 1 is succeeded, 2 is stalled
}

func (j *job) stall() {
	j.mu.Lock()
	if j.phase == 0 {
		j.phase = 2
	}
	j.mu.Unlock()
}

// StallOK is the example of #710: a stall timer in a race with the success of a
// job does not change its final state.
//
//lean:system
func StallOK() {
	j := &job{}
	done := make(chan int)
	stall := time.AfterFunc(2*short, func() { j.stall() })
	defer stall.Stop()
	go func() {
		stall.Reset(short)
		time.Sleep(short)
		j.mu.Lock()
		j.phase = 1
		j.mu.Unlock()
		stall.Stop()
		done <- 1
	}()
	<-done
	j.mu.Lock()
	if j.phase != 1 {
		panic("phase")
	}
	j.mu.Unlock()
}

// StallPanic is the same with a stall that does not look at the phase.
//
//lean:system
func StallPanic() {
	j := &job{}
	stall := time.AfterFunc(2*short, func() {
		j.mu.Lock()
		j.phase = 2
		j.mu.Unlock()
	})
	j.mu.Lock()
	j.phase = 1
	j.mu.Unlock()
	time.Sleep(4 * short)
	stall.Stop()
	j.mu.Lock()
	if j.phase != 1 {
		panic("phase")
	}
	j.mu.Unlock()
}

// DebounceOK sets a new timer for each event, as Kit does for file events.
//
//lean:system
func DebounceOK() {
	events := make(chan int)
	runs := make(chan int, 2)
	go func() {
		events <- 1
		events <- 2
		close(events)
	}()
	timer := time.AfterFunc(0, func() {})
	for e := range events {
		timer.Stop()
		timer = time.AfterFunc(short, func() { runs <- e })
	}
	last := <-runs
	_ = last
	timer.Stop()
}

// NilPanic calls a method of a nil timer.
//
//lean:system
func NilPanic() {
	var t *time.Timer
	t.Stop()
}

// MissingPanic resets the timer of a key that is not in the map.
//
//lean:system
func MissingPanic() {
	byID := map[int]*time.Timer{1: time.AfterFunc(short, func() {})}
	byID[1].Reset(short)
	byID[2].Reset(short)
}

// DeferStopOK stops the timer that the variable had at the defer.
//
//lean:system
func DeferStopOK() {
	done := make(chan int, 2)
	t := time.AfterFunc(short, func() { done <- 1 })
	defer t.Stop()
	t = time.AfterFunc(short, func() { done <- 2 })
	<-done
}

// WriteRace is a write of the function that main does not wait for.
//
//lean:system
func WriteRace() {
	n := 0
	time.AfterFunc(short, func() { n = 1 })
	time.Sleep(20 * short)
	n = 2
	_ = n
}

// AgainOK sets the timer again from its own function.
//
//lean:system
func AgainOK() {
	done := make(chan int)
	n := 0
	var mu sync.Mutex
	var t *time.Timer
	mu.Lock()
	t = time.AfterFunc(0, func() {
		mu.Lock()
		defer mu.Unlock()
		n++
		if n < 3 {
			t.Reset(0)
		} else {
			done <- 1
		}
	})
	mu.Unlock()
	<-done
}

// AfterFuncRace reads the duration of a timer with no lock.
//
//lean:system
func AfterFuncRace() {
	c := &config{d: short}
	done := make(chan int)
	go func() {
		c.d = 2 * short
		done <- 1
	}()
	time.AfterFunc(c.d, func() {})
	<-done
}

// ResetArgRace is the same for a Reset.
//
//lean:system
func ResetArgRace() {
	c := &config{d: short}
	done := make(chan int)
	t := time.AfterFunc(short, func() {})
	go func() {
		c.d = 2 * short
		done <- 1
	}()
	t.Reset(c.d)
	<-done
}

// ArgBeforeNilPanic computes the duration before the nil timer panics.
//
//lean:system
func ArgBeforeNilPanic() {
	var t *time.Timer
	c := &config{d: short}
	d := c.next()
	t.Reset(d)
}
