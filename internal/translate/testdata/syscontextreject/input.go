// Package syscontextreject has the uses of contexts and errors that a
// concurrent program has no model for.
package syscontextreject

import (
	"context"
	"errors"
	"time"
)

type myErr struct{ n int }

func (e myErr) Error() string { return "" }

type myErrs [1]int

func (e *myErrs) Error() string { return "" }

// Only the elements of a channel, of a slice and of an array have these types,
// and a call with two results.
type chanErr struct{ n int }

func (chanErr) Error() string { return "" }

type sliceErr struct{ n int }

func (sliceErr) Error() string { return "" }

type arrayErr struct{ n int }

func (arrayErr) Error() string { return "" }

type pairErr struct{ n int }

func (pairErr) Error() string { return "" }

func pair() (n int, e pairErr) { return }

type myCtx struct{ n int }

func (myCtx) Deadline() (t time.Time, ok bool) { return }
func (myCtx) Done() <-chan struct{}            { return nil }
func (myCtx) Err() error                       { return nil }
func (myCtx) Value(any) any                    { return nil }

var errMine = errors.New("mine")

func init() {
	context.DeadlineExceeded = nil
	p := &context.Canceled
	for _, context.Canceled = range []error{nil} {
	}
	_ = p
}

func fail() myErr { return myErr{1} }

//lean:system
func Funcs() {
	ctx, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()
	ctx = context.WithValue(ctx, 1, 2)
	ctx = context.WithoutCancel(ctx)
	_, _ = ctx.Deadline()
	_ = ctx.Value(1)
	_ = context.Cause(ctx)
	_ = context.AfterFunc(ctx, func() {})
	c2, cause := context.WithCancelCause(ctx)
	cause(nil)
	_ = c2
}

//lean:system
func Errors() {
	var err error = errMine
	err = errors.New("x")
	_ = err.Error()
	var e error = myErr{1}
	var f error
	f = fail()
	if e == f {
		panic("the same")
	}
	ch := make(chan myErr, 1)
	f = <-ch
	for _, f = range []myErr{} {
	}
	chans := make(chan chanErr)
	for f = range chans {
	}
	slices := []sliceErr{}
	for _, f = range slices {
	}
	var arrays [2]arrayErr
	for _, f = range arrays {
	}
	n := 0
	n, f = pair()
	_ = n
	var ctx context.Context = myCtx{1}
	_ = ctx
	var g error = &myErrs{}
	_ = g
}

//lean:system
func Functions() {
	stop := func() {}
	stop()
	var other func(int)
	other(1)
	_, cancel := context.WithCancel(context.Background())
	go cancel()
	for {
		defer cancel()
	}
}

type box struct {
	ctx context.Context
	n   int
}

func one() int { return 1 }

// Go reads the field and calls in no fixed order.
//
//lean:system
func Order() {
	b := &box{ctx: context.Background()}
	done := make(chan int)
	go func() {
		b.ctx = nil
		done <- 1
	}()
	x, err := b.n, b.ctx.Err()
	c, y := b.ctx.Done(), one()
	d, z := errors.Is(b.ctx.Err(), nil), b.n
	_, _, _, _, _, _ = x, err, c, y, d, z
	list := []context.Context{nil}
	var stop context.CancelFunc
	list[b.n], stop = context.WithCancel(context.Background())
	stop()
	context.Canceled = nil
	<-done
}
