// Package context has concurrent programs with context.WithCancel. The end of
// each name says what a run can do, in Go and in the model.
package context

import (
	"context"
	"errors"
	"sync"
)

// The worker stops when main cancels. The wait gives the end of the worker.
//
//lean:system
func WorkerOK() {
	ctx, cancel := context.WithCancel(context.Background())
	jobs := make(chan int)
	var wg sync.WaitGroup
	wg.Add(1)
	go work(ctx, jobs, &wg)
	jobs <- 1
	cancel()
	wg.Wait()
	if ctx.Err() != context.Canceled {
		panic("no error")
	}
}

func work(ctx context.Context, jobs <-chan int, wg *sync.WaitGroup) {
	defer wg.Done()
	for {
		select {
		case <-jobs:
		case <-ctx.Done():
			return
		}
	}
}

// Nothing cancels the context.
//
//lean:system
func NoCancelDeadlock() {
	ctx, cancel := context.WithCancel(context.Background())
	_ = cancel
	<-ctx.Done()
}

// The Done channels of Background and TODO are nil.
//
//lean:system
func BackgroundDeadlock() {
	ctx := context.Background()
	select {
	case <-ctx.Done():
	case <-context.TODO().Done():
	}
}

//lean:system
func RootsOK() {
	first := make(chan int) // channel 0 of the model is no Done channel
	close(first)
	a, b := context.Background(), context.TODO()
	if a != context.Background() || a == b || a.Err() != nil || b.Err() != nil {
		panic("roots")
	}
	if a.Done() != nil || context.TODO().Done() != nil {
		panic("a channel")
	}
}

// A goroutine can see the parent cancelled and the child not. Go does this in
// very few runs, so the name says nothing.
//
//lean:system
func Apart() {
	parent, cancel := context.WithCancel(context.Background())
	child, stop := context.WithCancel(parent)
	defer stop()
	done := make(chan int)
	go func() {
		<-parent.Done()
		select {
		case <-child.Done():
		default:
			panic("the child is not cancelled")
		}
		done <- 1
	}()
	cancel()
	<-done
}

// A cancel of one child does not wait for the other child, which the cancel of
// the parent has not reached yet. Go does this in very few runs too.
//
//lean:system
func Sibling() {
	parent, cancel := context.WithCancel(context.Background())
	a, stopA := context.WithCancel(parent)
	b, stopB := context.WithCancel(parent)
	defer stopB()
	go cancelAll(cancel)
	seen := parent.Err() != nil
	stopA()
	if a.Err() == nil {
		return
	}
	if seen && b.Err() == nil {
		panic("the sibling is not cancelled")
	}
}

// The children are cancelled in any order: the second one can be the first.
// In Go another goroutine sees it in few runs.
//
//lean:system
func SecondFirst() {
	parent, cancel := context.WithCancel(context.Background())
	a, stopA := context.WithCancel(parent)
	b, stopB := context.WithCancel(parent)
	defer stopA()
	defer stopB()
	go cancelAll(cancel)
	<-b.Done()
	if a.Err() == nil {
		panic("the first child is not cancelled")
	}
}

func cancelAll(cancel context.CancelFunc) { cancel() }

// The children are cancelled when cancel returns.
//
//lean:system
func ChildrenOK() {
	parent, cancel := context.WithCancel(context.Background())
	a, stopA := context.WithCancel(parent)
	b, stopB := context.WithCancel(parent)
	c, stopC := context.WithCancel(a)
	cancel()
	if a.Err() == nil || b.Err() == nil || c.Err() == nil {
		panic("not cancelled")
	}
	stopA()
	stopB()
	stopC()
}

// A context is cancelled before the contexts below it.
//
//lean:system
func ParentFirstOK() {
	top, cancel := context.WithCancel(context.Background())
	mid, stopMid := context.WithCancel(top)
	low, stopLow := context.WithCancel(mid)
	go cancelAll(cancel)
	if low.Err() != nil && mid.Err() == nil {
		panic("the lower one is first")
	}
	stopLow()
	stopMid()
}

// A cancel of a child does not go up, and not to the other child.
//
//lean:system
func UpOK() {
	parent, cancel := context.WithCancel(context.Background())
	a, stopA := context.WithCancel(parent)
	b, stopB := context.WithCancel(parent)
	stopA()
	<-a.Done()
	if parent.Err() != nil || b.Err() != nil {
		panic("cancelled")
	}
	stopB()
	cancel()
}

// The child of a cancelled context is cancelled from the start.
//
//lean:system
func LateChildOK() {
	parent, cancel := context.WithCancel(context.TODO())
	cancel()
	child, stop := context.WithCancel(parent)
	defer stop()
	<-child.Done()
	if !errors.Is(child.Err(), context.Canceled) {
		panic("not cancelled")
	}
}

// Two calls of one CancelFunc, from two goroutines.
//
//lean:system
func TwiceOK() {
	ctx, cancel := context.WithCancel(context.Background())
	child, stop := context.WithCancel(ctx)
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		cancel()
		if child.Err() == nil {
			panic("after cancel in the goroutine")
		}
	}()
	cancel()
	if child.Err() == nil {
		panic("after cancel")
	}
	wg.Wait()
	stop()
	cancel()
}

// A worker can start one more job after the cancel: select takes any case
// that can run.
//
//lean:system
func LateWorkPanic() {
	ctx, cancel := context.WithCancel(context.Background())
	jobs := make(chan int, 1)
	jobs <- 1
	cancel()
	select {
	case <-jobs:
		panic("work after the cancel")
	case <-ctx.Done():
	}
}

// With a look at Err first, there is no work after the cancel.
//
//lean:system
func NoLateWorkOK() {
	ctx, cancel := context.WithCancel(context.Background())
	jobs := make(chan int, 1)
	jobs <- 1
	cancel()
	if ctx.Err() == nil {
		select {
		case <-jobs:
			panic("work after the cancel")
		case <-ctx.Done():
		}
	}
}

//lean:system
func NilContextPanic() {
	var ctx context.Context
	<-ctx.Done()
}

//lean:system
func NilErrPanic() {
	var ctx context.Context
	if ctx.Err() == nil {
		return
	}
}

//lean:system
func NilParentPanic() {
	var ctx context.Context
	_, cancel := context.WithCancel(ctx)
	cancel()
}

//lean:system
func NilCancelPanic() {
	var cancel context.CancelFunc
	if cancel == nil {
		cancel()
	}
}

// Go calls the function at the return, and the panic is there: after the
// receive, which waits forever.
//
//lean:system
func NilDeferDeadlock() {
	var cancel context.CancelFunc
	defer cancel()
	ch := make(chan int)
	<-ch
}

//lean:system
func NilDeferPanic() {
	var cancel context.CancelFunc
	defer cancel()
}

// defer takes the function at the defer statement.
//
//lean:system
func DeferValueOK() {
	first := make(chan context.Context, 1)
	second := make(chan context.Context, 1)
	deferValue(first, second)
	a, b := <-first, <-second
	if a.Err() == nil {
		panic("the first is not cancelled")
	}
	if b.Err() != nil {
		panic("the second is cancelled")
	}
}

func deferValue(first, second chan<- context.Context) {
	a, cancel := context.WithCancel(context.Background())
	defer cancel()
	first <- a
	b, stop := context.WithCancel(context.Background())
	cancel = stop
	second <- b
}

// defer takes the function of a field and of an element at the defer too.
//
//lean:system
func DeferPartsOK() {
	first := make(chan context.Context, 2)
	second := make(chan context.Context, 2)
	deferField(first, second)
	deferElement(first, second)
	for i := 0; i < 2; i++ {
		a, b := <-first, <-second
		if a.Err() == nil || b.Err() != nil {
			panic("the wrong one is cancelled")
		}
	}
}

func deferField(first, second chan<- context.Context) {
	s := &server{}
	a, cancel := context.WithCancel(context.Background())
	s.stop = cancel
	defer s.stop()
	first <- a
	b, stop := context.WithCancel(context.Background())
	s.stop = stop
	second <- b
}

func deferElement(first, second chan<- context.Context) {
	a, cancel := context.WithCancel(context.Background())
	stops := []context.CancelFunc{cancel}
	defer stops[0]()
	first <- a
	b, stop := context.WithCancel(context.Background())
	stops[0] = stop
	second <- b
}

type server struct {
	ctx  context.Context
	stop context.CancelFunc
	mu   sync.Mutex
	err  error
}

type request struct {
	ctx context.Context
	n   int
}

// A struct with a context and no lock is a value.
//
//lean:system
func StructValueOK() {
	ctx, cancel := context.WithCancel(context.Background())
	r := request{ctx, 1}
	cancel()
	<-r.ctx.Done()
	q := r
	r = request{n: 1}
	if q == r || q.ctx.Err() == nil || q != (request{ctx, 1}) {
		panic("the request")
	}
}

func newContext(parent context.Context) (ctx context.Context, cancel context.CancelFunc) {
	ctx, cancel = context.WithCancel(parent)
	return ctx, cancel
}

func (s *server) run(done chan<- struct{}) {
	<-s.ctx.Done()
	s.mu.Lock()
	s.err = s.ctx.Err()
	s.mu.Unlock()
	close(done)
}

// Contexts, a CancelFunc and an error in the fields of a struct.
//
//lean:system
func FieldsOK() {
	s := &server{}
	if s.ctx != nil || s.stop != nil || s.err != nil {
		panic("not nil")
	}
	s.ctx, s.stop = newContext(context.Background())
	done := make(chan struct{})
	go s.run(done)
	s.stop()
	<-done
	s.mu.Lock()
	err := s.err
	s.mu.Unlock()
	if err == nil || errors.Is(err, context.DeadlineExceeded) || err != context.Canceled {
		panic("the error")
	}
}

// Two goroutines write the error with no lock.
//
//lean:system
func ErrorRace() {
	ctx, cancel := context.WithCancel(context.Background())
	var err error
	done := make(chan int)
	go func() {
		err = ctx.Err()
		done <- 1
	}()
	err = ctx.Err()
	<-done
	if err != nil {
		panic("an error")
	}
	cancel()
}

// The write before the cancel is before each read after Done.
//
//lean:system
func PublishOK() {
	ctx, cancel := context.WithCancel(context.Background())
	n := 0
	done := make(chan int)
	go func() {
		<-ctx.Done()
		if n != 1 {
			panic("n")
		}
		done <- 1
	}()
	n = 1
	cancel()
	<-done
}

// A read with no wait for the cancel.
//
//lean:system
func NoWaitRace() {
	ctx, cancel := context.WithCancel(context.Background())
	n := 0
	done := make(chan int)
	go func() {
		if ctx.Err() == nil && n == 5 {
			panic("n")
		}
		done <- 1
	}()
	n = 1
	cancel()
	<-done
}

// The context of a variable that a goroutine shares, and that the program
// assigns under a lock.
//
//lean:system
func ReassignOK() {
	var mu sync.Mutex
	ctx, cancel := context.WithCancel(context.Background())
	done := make(chan int)
	go func() {
		mu.Lock()
		c := ctx
		mu.Unlock()
		<-c.Done()
		done <- 1
	}()
	mu.Lock()
	ctx, cancel = context.WithCancel(ctx)
	mu.Unlock()
	cancel()
	mu.Lock()
	first := ctx
	mu.Unlock()
	if first.Err() == nil {
		panic("not cancelled")
	}
	select {
	case <-done:
	default:
	}
}

// Contexts are equal if they are the same one.
//
//lean:system
func EqualOK() {
	a, stopA := context.WithCancel(context.Background())
	b, stopB := context.WithCancel(context.Background())
	list := []context.Context{a, b, nil}
	stops := map[string]func(){"a": stopA}
	c := list[0]
	if c != a || c == b || list[2] != nil || stops["b"] != nil {
		panic("equal")
	}
	stops["a"]()
	stopB()
	if a.Err() != b.Err() {
		panic("the errors")
	}
}

func nilResults() (_ request, _ context.Context, _ context.CancelFunc, err error) { return }

// A return with no values gives nil, also for a result that is _.
//
//lean:system
func NilResultsOK() {
	first, cancel := context.WithCancel(context.Background())
	r, ctx, stop, err := nilResults()
	if r != (request{}) || ctx != nil || ctx == first || stop != nil || err != nil {
		panic("not nil")
	}
	cancel()
}

type signal struct {
	done <-chan struct{}
	n    int
}

// These comparisons do not compare the Done channels of two contexts.
//
//lean:system
func CompareDoneOK() {
	ctx, cancel := context.WithCancel(context.Background())
	never := context.Background()
	quit := make(chan struct{})
	c, d := make(chan int), make(chan int)
	var in, out <-chan int = c, d
	if in == out {
		panic("the channels of integers")
	}
	s := signal{ctx.Done(), 1}
	if ctx.Done() == nil || never.Done() != nil || s.done == nil || ctx.Done() == quit || s.n != 1 {
		panic("the comparison")
	}
	cancel()
	<-s.done
}
