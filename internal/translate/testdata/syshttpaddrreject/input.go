package p

import "net/http"

//lean:system
func MutateAddress() {
	mux := http.NewServeMux()
	server := &http.Server{Handler: mux}
	(server.Addr) = ":0"
	server.Addr += "0"
	_ = &(server.Addr)
	for _, server.Addr = range []string{":1"} {
	}
	server.ListenAndServe()
}
