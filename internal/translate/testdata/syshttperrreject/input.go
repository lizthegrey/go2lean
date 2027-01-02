package p

import http "net/http"

func writes() {
	http.ErrServerClosed = nil
	_ = &http.ErrServerClosed
}

//lean:system
func Closed() {
	if http.ErrServerClosed == nil {
		panic("http")
	}
}
