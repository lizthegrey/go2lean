// Package shutdown is a server that stops its work with a context.
package shutdown

import (
	"context"
	"sync"
)

// Run starts a server with two requests, and stops it at any point. Each
// request has a context of its own, a child of the context of the server.
//
// The proof: for each schedule, no deadlock, no panic and no data race
// (Run.safe). So Run ends only after both requests, each request ends with
// the error of its context, and a request that has seen the end of the server
// finds its own context cancelled when it stops.
//
//lean:system
func Run() {
	ctx, stop := context.WithCancel(context.Background())
	var wg sync.WaitGroup
	for i := 0; i < 2; i++ {
		wg.Add(1)
		go handle(ctx, &wg)
	}
	stop()
	wg.Wait()
	if ctx.Err() == nil {
		panic("the server is not stopped")
	}
}

// handle is one request: it waits for the end of the server.
func handle(server context.Context, wg *sync.WaitGroup) {
	defer wg.Done()
	ctx, cancel := context.WithCancel(server)
	defer cancel()
	<-ctx.Done()
	if err := ctx.Err(); err != context.Canceled {
		panic("no error")
	}
	if server.Err() == nil {
		panic("the request ended before the server")
	}
}
