package p

import (
	"context"
	"net/http"
)

func configured(counter *int) string {
	*counter += 1
	return "127.0.0.1:0"
}

//lean:system
func ReadServerAddress() {
	mux := http.NewServeMux()
	count := 0
	server := &http.Server{Handler: mux, Addr: configured(&count)}
	if count != 1 || server.Addr != "127.0.0.1:0" {
		panic("wrong configured address")
	}
	copied := make(chan string)
	go func() {
		copied <- server.Addr
	}()
	address := <-copied
	if address != server.Addr || count != 1 {
		panic("wrong address read")
	}
	server.Shutdown(context.Background())
	server.ListenAndServe()
}

//lean:system
func ReadDefaultAddress() {
	mux := http.NewServeMux()
	server := &http.Server{Handler: mux}
	if server.Addr != "" {
		panic("wrong zero address")
	}
	server.Shutdown(context.Background())
	server.ListenAndServe()
}
