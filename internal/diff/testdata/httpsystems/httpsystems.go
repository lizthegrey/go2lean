package httpsystems

import (
	"context"
	"errors"
	"net"
	"net/http"
)

//lean:system
func ShutdownBeforeListenOK() {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	mux := http.NewServeMux()
	mux.HandleFunc("/", func(w http.ResponseWriter, _ *http.Request) {
		w.Header().Set("Content-Type", "text/plain")
		_, err := w.Write([]byte("hello"))
		if err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
		}
	})
	server := &http.Server{
		Addr:    "127.0.0.1:0",
		Handler: mux,
		BaseContext: func(net.Listener) context.Context {
			return ctx
		},
	}
	cancel()
	if err := server.Shutdown(ctx); err != nil {
		panic(err)
	}
	if err := server.ListenAndServe(); err == nil || !errors.Is(err, http.ErrServerClosed) {
		panic(err)
	}
}

//lean:system
func ListenFailurePanic() {
	mux := http.NewServeMux()
	server := &http.Server{Addr: "localhost:-1", Handler: mux}
	if err := server.ListenAndServe(); err != nil && !errors.Is(err, http.ErrServerClosed) {
		panic(err)
	}
}

//lean:system
func ConcurrentShutdown() {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	mux := http.NewServeMux()
	mux.HandleFunc("/logs/{task}", func(w http.ResponseWriter, _ *http.Request) {
		http.Error(w, "missing", http.StatusNotFound)
	})
	server := &http.Server{Addr: "127.0.0.1:0", Handler: mux}
	go func() {
		<-ctx.Done()
		_ = server.Shutdown(ctx)
	}()
	cancel()
	if err := server.ListenAndServe(); err == nil {
		panic("ListenAndServe returned nil")
	}
}
