// Package hiddenrace has programs where the default case of a select runs
// because a buffered channel is full or empty (issue #941). In Go, this puts no
// order between the goroutines. The end of the name of each program says what
// the search must find, and Go's race detector agrees, but for NeverFull,
// LateDefault and LateReader.
package hiddenrace

import (
	"sync"
	"sync/atomic"
)

// FullRace: the channel is full, so the goroutine has written x. The write and
// the read are a data race all the same.
//
//lean:system
func FullRace() {
	x := 0
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		r = 2
	default:
		r = x
	}
	if r == 2 {
		<-ch
	}
	<-done
}

// EmptyRace: the same with a receive from a channel that the goroutine empties.
//
//lean:system
func EmptyRace() {
	x := 0
	ch := make(chan int, 1)
	done := make(chan int, 1)
	ch <- 1
	go func() {
		x = 1
		<-ch
		done <- 1
	}()
	r := 0
	select {
	case <-ch:
		ch <- 1
	default:
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// AfterRace: the use is after the select, and it is a write. The channel has
// room for two values, and the select has another case, which never runs.
//
//lean:system
func AfterRace() {
	x := 0
	ch := make(chan int, 2)
	never := make(chan int)
	done := make(chan int, 1)
	go func() {
		ch <- 1
		x = 1
		ch <- 2
		done <- 1
	}()
	full := false
	select {
	case ch <- 3:
	case <-never:
	default:
		full = true
	}
	if full {
		x = 2
	}
	if !full {
		<-ch
	}
	<-done
	if x == 0 {
		panic("x is 0")
	}
}

type box struct {
	n  int
	ch chan int
}

func (b *box) try() bool {
	select {
	case b.ch <- 2:
		return true
	default:
		return false
	}
}

func (b *box) fill(done chan<- int) {
	b.n = 1
	b.ch <- 1
	done <- 1
}

// MethodRace: the select is in a method, and the variable is a field.
//
//lean:system
func MethodRace() {
	b := &box{ch: make(chan int, 1)}
	done := make(chan int, 1)
	go b.fill(done)
	sent := b.try()
	r := 0
	if sent {
		<-b.ch
	} else {
		r = b.n
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// AddRace: the default case hides that the first Add has no order with the
// Wait. The Done waits for release, so that the Wait has to wait in most runs:
// Go's race detector looks only at such a Wait.
//
//lean:system
func AddRace() {
	var wg sync.WaitGroup
	ch := make(chan int, 1)
	release := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		wg.Add(1)
		ch <- 1
		<-release
		wg.Done()
		done <- 1
	}()
	select {
	case ch <- 2:
		<-ch
		release <- 1
	default:
		go func() { release <- 1 }()
		wg.Wait()
	}
	<-done
}

// NeverFull has no data race in Go: the channel has room for each value, so the
// default case never runs. The search finds a race: it does not know which
// default cases can run.
//
//lean:system
func NeverFull() {
	x := 0
	ch := make(chan int, 2)
	done := make(chan int, 1)
	go func() {
		x = 1
		ch <- 1
		done <- 1
	}()
	select {
	case ch <- 2:
	default:
		x = 2
	}
	<-done
	if x == 0 {
		panic("x is 0")
	}
}

// WaitOK: the default case waits for the goroutine before it reads x.
//
//lean:system
func WaitOK() {
	x := 0
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		ch <- 1
		done <- 1
	}()
	select {
	case ch <- 2:
		<-ch
		<-done
	default:
		<-done
		if x != 1 {
			panic("x is not 1")
		}
	}
}

// AtomicOK: the variable is atomic.
//
//lean:system
func AtomicOK() {
	var x atomic.Int64
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x.Store(1)
		ch <- 1
		done <- 1
	}()
	select {
	case ch <- 2:
		<-ch
	default:
		x.Store(2)
	}
	<-done
}

// TokenOK: the channel is a lock, and a goroutine that does not get it goes on.
//
//lean:system
func TokenOK() {
	x := 0
	sem := make(chan int, 1)
	done := make(chan int, 2)
	for range 2 {
		go func() {
			select {
			case sem <- 1:
				x++
				<-sem
			default:
			}
			done <- 1
		}()
	}
	<-done
	<-done
	if x < 1 || x > 2 {
		panic("x")
	}
}

// ClosedOK: a closed channel stays closed, so the default case never runs. The
// channel is not empty.
//
//lean:system
func ClosedOK() {
	x := 0
	ch := make(chan int, 1)
	done := make(chan int, 1)
	ch <- 1
	close(ch)
	go func() {
		x = 1
		done <- 1
	}()
	select {
	case <-ch:
	default:
		x = 2
	}
	<-done
	if x == 0 {
		panic("x is 0")
	}
}

// AloneOK: no other goroutine is there that could empty the channel, so the
// default case never runs.
//
//lean:system
func AloneOK() {
	x := 0
	ch := make(chan int, 1)
	ch <- 1
	if x != 0 {
		panic("x is not 0")
	}
	select {
	case <-ch:
	default:
		go func() { x = 1 }()
		x = 2
	}
}

// NoRaceOK: only a data race counts after a default case that cannot run. It
// is no panic, no deadlock, and the condition is true in each state.
//
//lean:system
//lean:always bad == 0
func NoRaceOK() {
	bad := 0
	ch := make(chan int, 2)
	never := make(chan int)
	done := make(chan int, 1)
	go func() {
		ch <- 1
		done <- 1
	}()
	select {
	case ch <- 2:
	default:
		bad = 1
		select {
		case <-never:
		case <-done:
			panic("the channel has room")
		}
	}
	<-done
	if bad != 0 {
		panic("bad")
	}
}

// UnlockRace: the default case unlocks what the goroutine has locked. Go orders
// no Lock before the Unlock of another goroutine.
//
//lean:system
func UnlockRace() {
	x := 0
	var mu sync.Mutex
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		mu.Lock()
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		<-ch
	default:
		mu.Unlock()
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// UnlockOK: the same, and the default case waits for the goroutine.
//
//lean:system
func UnlockOK() {
	x := 0
	var mu sync.Mutex
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		mu.Lock()
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		<-ch
		<-done
	default:
		mu.Unlock()
		<-done
		r = x
	}
	if r > 1 {
		panic("r")
	}
}

// RWUnlockRace: the same as UnlockRace with the writer of an RWMutex.
//
//lean:system
func RWUnlockRace() {
	x := 0
	var mu sync.RWMutex
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		mu.Lock()
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		<-ch
	default:
		mu.Unlock()
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// RWUnlockOK: the same, and the default case waits for the goroutine.
//
//lean:system
func RWUnlockOK() {
	x := 0
	var mu sync.RWMutex
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		mu.Lock()
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		<-ch
		<-done
	default:
		mu.Unlock()
		<-done
		r = x
	}
	if r > 1 {
		panic("r")
	}
}

// RUnlockRace: the same as UnlockRace with a reader of an RWMutex.
//
//lean:system
func RUnlockRace() {
	x := 0
	var mu sync.RWMutex
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		mu.RLock()
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		<-ch
	default:
		mu.RUnlock()
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// RUnlockOK: the same, and the default case waits for the goroutine.
//
//lean:system
func RUnlockOK() {
	x := 0
	var mu sync.RWMutex
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		mu.RLock()
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		<-ch
		<-done
	default:
		mu.RUnlock()
		<-done
		r = x
	}
	if r > 1 {
		panic("r")
	}
}

// DoneRace: the default case has the Done for the Add of the goroutine. Go
// orders no Add before a Done.
//
//lean:system
func DoneRace() {
	x := 0
	var wg sync.WaitGroup
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		wg.Add(1)
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		<-ch
	default:
		wg.Done()
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// DoneOK: the same, and the default case waits for the goroutine.
//
//lean:system
func DoneOK() {
	x := 0
	var wg sync.WaitGroup
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		wg.Add(1)
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		<-ch
		<-done
	default:
		wg.Done()
		<-done
		r = x
	}
	if r > 1 {
		panic("r")
	}
}

// AddBackRace: the default case takes back the Add of the goroutine and its own
// one, so the counter is 0 at the Wait.
//
//lean:system
func AddBackRace() {
	x := 0
	var wg sync.WaitGroup
	wg.Add(1)
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		wg.Add(1)
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		<-ch
	default:
		wg.Add(-2)
		wg.Wait()
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// AddMoreRace: the counter has room for the last Add only after the Add of the
// goroutine.
//
//lean:system
func AddMoreRace() {
	x := 0
	var wg sync.WaitGroup
	wg.Add(2147483647)
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		wg.Add(-2147483647)
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		<-ch
	default:
		wg.Add(1)
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}

// LateReader has a data race in the memory model of Go, and the race detector
// does not report it: the RUnlock is ordered before the Lock of the second
// goroutine, but that Lock is not ordered before the Unlock in the default case,
// so nothing orders the RUnlock before the last Lock.
//
//lean:system
func LateReader() {
	x := 0
	var mu sync.RWMutex
	ch := make(chan int, 1)
	reading := make(chan int, 1)
	done := make(chan int, 2)
	go func() {
		mu.RLock()
		reading <- 1
		x = 1
		mu.RUnlock()
		done <- 1
	}()
	<-reading
	go func() {
		mu.Lock()
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		<-ch
	default:
		mu.Unlock()
		mu.Lock()
		r = x
		mu.Unlock()
	}
	<-done
	<-done
	if r > 1 {
		panic("r")
	}
}

// LateDefault has no data race in Go: the default case runs only in the second
// pass, after the receive that orders x. The search lets it run in the first
// pass too, and finds a race.
//
//lean:system
func LateDefault() {
	x := 0
	ch := make(chan int, 1)
	ready := make(chan int, 1)
	go func() {
		x = 1
		ready <- 1
	}()
	r := 0
	for range 2 {
		select {
		case ch <- 2:
			<-ready
		default:
			r = x
		}
	}
	if r != 1 {
		panic("r is not 1")
	}
}

// BothRace needs the rule for the default case and the rule for the first Add
// (issue #952): the Add of the goroutine can be the first one, the counter is
// not 0 before it has run, and only the full channel says that it has.
//
//lean:system
func BothRace() {
	var wg sync.WaitGroup
	ch := make(chan int, 1)
	added := make(chan int, 1)
	release := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		wg.Add(1)
		added <- 1
		ch <- 1
		<-release
		wg.Done()
		done <- 1
	}()
	wg.Add(1)
	select {
	case ch <- 2:
		<-ch
		release <- 1
	default:
		go func() {
			<-added
			wg.Done()
			release <- 1
		}()
		wg.Wait()
	}
	<-done
}

// BothOK: the same, and the Wait comes after a receive that orders the Add.
//
//lean:system
func BothOK() {
	var wg sync.WaitGroup
	ch := make(chan int, 1)
	added := make(chan int, 1)
	release := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		wg.Add(1)
		added <- 1
		ch <- 1
		<-release
		wg.Done()
		done <- 1
	}()
	wg.Add(1)
	select {
	case ch <- 2:
		<-ch
		release <- 1
	default:
		<-added
		go func() {
			wg.Done()
			release <- 1
		}()
		wg.Wait()
	}
	<-done
}

// MarkOK: the search can run the large Add before the first Add of the
// goroutine, which then goes on. Its next Add is not the first one, and can run
// next to the Wait.
//
//lean:system
func MarkOK() {
	var wg sync.WaitGroup
	ch := make(chan int, 1)
	begin := make(chan int, 1)
	added := make(chan int, 1)
	go func() {
		wg.Add(1)
		ch <- 1
		<-begin
		added <- 1
		wg.Add(-5)
		wg.Add(1)
		wg.Add(-2147483643)
	}()
	select {
	case ch <- 2:
		<-ch
		<-ch
	default:
	}
	wg.Add(-1)
	wg.Add(2147483647)
	begin <- 1
	<-added
	wg.Wait()
}

// MisusePanic: the race after the panic is none of the program, so run-diff can
// compare it (TestSystemsHiddenRace of internal/diff).
//
//lean:system
func MisusePanic() {
	x := 0
	var wg sync.WaitGroup
	wg.Done()
	go func() { x = 1 }()
	x = 2
	if x == 0 {
		panic("x is 0")
	}
}

// RoomPanic has a panic in some schedules, and in the others a race that the
// default case hides.
//
//lean:system
func RoomPanic() {
	x := 0
	ch := make(chan int, 1)
	done := make(chan int, 1)
	go func() {
		x = 1
		ch <- 1
		done <- 1
	}()
	r := 0
	select {
	case ch <- 2:
		panic("the channel has room")
	default:
		r = x
	}
	<-done
	if r > 1 {
		panic("r")
	}
}
