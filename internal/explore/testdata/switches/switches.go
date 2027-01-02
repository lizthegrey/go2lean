// Package switches has the rules of a switch in a concurrent program. The end
// of each name says what the search must find, and what Go does: OK, Panic,
// Race or Deadlock. Each program panics on another case than the one of Go.
package switches

import (
	"context"
	"sync"
	"sync/atomic"
)

// Values takes the first equal case, and default only if there is none, also
// if default is not the last clause.
//
//lean:system
func ValuesOK() {
	got := 0
	for i := 0; i < 5; i++ {
		switch i {
		default:
			got += 1000
		case 0, 3:
			got += 1
		case 1:
			got += 10
		case 2:
		}
	}
	if got != 1012 {
		panic("the wrong case")
	}
}

// Conditions has no value: the first true case is taken.
//
//lean:system
func ConditionsOK() {
	x, got := 5, 0
	switch {
	case x < 3:
		got = 1
	case x < 10:
		got = 2
	case x < 20:
		got = 3
	}
	switch true {
	case got == 1, got == 3:
		panic("the wrong case")
	}
	switch false {
	case got == 2:
		panic("the case is not false")
	default:
		got = 7
	}
	if got != 7 {
		panic("default did not run")
	}
}

// Fall goes to the next body with fallthrough, also into a default that is in
// the middle, and does not compute the condition of that case.
//
//lean:system
func FallOK() {
	got := 0
	switch 1 {
	case 1:
		got += 1
		fallthrough
	default:
		got += 10
		fallthrough
	case 2:
		got += 100
	case 3:
		got += 1000
	}
	if got != 111 {
		panic("the wrong bodies")
	}
}

// Loop has a break that ends the switch, and a continue that is for the loop.
//
//lean:system
func LoopOK() {
	got := 0
	for i := 0; i < 4; i++ {
		switch {
		case i == 1:
			continue
		case i == 2:
			if got == 1 {
				break
			}
			got += 100
		default:
			got++
			continue
		}
		got += 10
	}
	if got != 12 {
		panic("the wrong loop")
	}
}

// Once computes the value once: a case that changes the variable does not
// change the value of the switch.
//
//lean:system
func OnceOK() {
	ch := make(chan int, 2)
	ch <- 1
	ch <- 2
	switch <-ch {
	case 2:
		panic("the value is received again")
	case 1:
	}
	if v := <-ch; v != 2 {
		panic("the value is received more than once")
	}
	switch x := next(1); x {
	case 1:
		panic("the wrong value")
	case 2:
		x = 3
		if x == 2 {
			panic("the wrong variable")
		}
	}
	switch next(2) {
	case 3:
	default:
		panic("the wrong result")
	}
}

func next(n int) int { return n + 1 }

type point struct{ x, y int }

// Types compares strings, structs, booleans and errors.
//
//lean:system
func TypesOK() {
	phase, p, ok := "failed", point{1, 2}, true
	switch phase {
	case "pending", "waiting":
		panic("string")
	case "failed":
		ok = !ok
	}
	switch p {
	case point{2, 1}:
		panic("struct")
	case point{1, 2}:
	default:
		panic("no struct")
	}
	switch ok {
	case true:
		panic("bool")
	}
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	switch ctx.Err() {
	case nil:
		panic("nil")
	case context.Canceled:
	default:
		panic("not canceled")
	}
}

// Reads reads shared memory in the cases, one after the other: the second case
// is not computed if the first one is taken. Else it would be a data race.
//
//lean:system
func ReadsOK() {
	n := 0
	var flag atomic.Bool
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		n = 1
		flag.Store(true)
	}()
	switch {
	case !flag.Load():
	case n != 1:
		panic("the write is not seen")
	}
	wg.Wait()
	switch n {
	case 1:
	default:
		panic("the write is lost")
	}
}

// ValueRace reads the shared variable of its value with no lock: a data race.
//
//lean:system
func ValueRace() {
	n := 0
	go func() { n = 1 }()
	switch n {
	case 5:
	}
}

// Unlocks defers a call in a case: it runs only if the case is taken.
//
//lean:system
func UnlocksOK() {
	var a, b sync.Mutex
	b.Lock()
	lockOne(&a, &b, 1)
	a.Lock()
	b.Unlock()
}

func lockOne(a, b *sync.Mutex, n int) {
	switch n {
	case 1:
		a.Lock()
		defer a.Unlock()
	case 2:
		defer b.Unlock()
	}
}

// CaseRace reads the shared variable in a case that Go computes, because the
// case before it is not taken.
//
//lean:system
func CaseRace() {
	n, x := 0, 1
	go func() { n = 1 }()
	switch {
	case x == 2:
	case n == 5:
	}
}

// TakenPanic panics in the case that is taken.
//
//lean:system
func TakenPanic() {
	switch x := next(0); {
	case x == 0:
	case x == 1:
		panic("taken")
	}
}

// ReceiveDeadlock waits for its value forever.
//
//lean:system
func ReceiveDeadlock() {
	ch := make(chan int)
	switch <-ch {
	}
}

// EitherOK has a value that depends on the schedule: each case can run.
//
//lean:system
func EitherOK() {
	ch := make(chan int, 2)
	go func() { ch <- 1 }()
	go func() { ch <- 2 }()
	sum := 0
	for i := 0; i < 2; i++ {
		switch v := <-ch; v {
		case 1:
			sum += 1
		case 2:
			sum += 10
		default:
			panic("another value")
		}
	}
	if sum != 11 {
		panic("a case is missing")
	}
}

// add notes a call in log, and gives v.
func add(log *int, digit, v int) int {
	*log = *log*10 + digit
	return v
}

// CallsInCasesOK calls the value once, and the cases from left to right until
// one is equal.
//
//lean:system
func CallsInCasesOK() {
	log := 0
	got := 0
	switch add(&log, 1, 7) {
	case add(&log, 2, 5), add(&log, 3, 6):
		got = 1
	case add(&log, 4, 7), add(&log, 5, 7):
		got = 2
	case add(&log, 6, 7):
		got = 3
	default:
		got = 4
	}
	if got != 2 || log != 1234 {
		panic("the wrong calls")
	}
}

// ConditionCallsOK stops at the first condition that is true, and at the first
// operand that decides it.
//
//lean:system
func ConditionCallsOK() {
	log := 0
	switch {
	case add(&log, 1, 0) > 0 && add(&log, 2, 1) > 0:
		panic("the wrong case")
	case add(&log, 3, 1) > 0 || add(&log, 4, 1) > 0:
	case add(&log, 5, 1) > 0:
		panic("the wrong case")
	}
	if log != 13 {
		panic("the wrong calls")
	}
}

// CallInCaseDeadlock waits in a case for a value that never comes.
//
//lean:system
func CallInCaseDeadlock() {
	ch := make(chan int)
	switch 1 {
	case take(ch):
	}
}

func take(ch chan int) int {
	v := <-ch
	return v
}

// The call in a case reads x, and another goroutine writes it.
//
//lean:system
func CallInCaseRace() {
	x := 0
	go func() { x = 1 }()
	switch 1 {
	case add(&x, 1, 1):
	}
}
