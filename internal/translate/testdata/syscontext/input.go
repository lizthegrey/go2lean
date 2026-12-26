// Package syscontext has a concurrent program with a context.
package syscontext

import (
	"context"
	"errors"
)

type server struct {
	ctx  context.Context
	stop func()
	err  error
}

//lean:system
//lean:always n <= 1
func Run() {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	s := &server{ctx: ctx, stop: cancel}
	done := make(chan error, 1)
	go func() {
		<-s.ctx.Done()
		done <- s.ctx.Err()
	}()
	n := 0
	s.stop()
	err := <-done
	if errors.Is(err, context.Canceled) && err != nil {
		n++
	}
	var child, stop = context.WithCancel(context.TODO())
	stop()
	s.ctx, _ = context.WithCancel(child)
	s.err = s.ctx.Err()
}
