package lib

import (
	"context"
	"net/http"
)

// Serve has the form of the servers that a concurrent program can have.
func Serve() {
	mux := http.NewServeMux()
	srv := &http.Server{Addr: "localhost:3000", Handler: mux}
	done := make(chan struct{})
	go func() {
		srv.ListenAndServe()
		close(done)
	}()
	srv.Shutdown(context.Background())
	<-done
}
