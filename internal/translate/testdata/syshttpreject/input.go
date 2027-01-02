// Package syshttpreject has servers that can panic during registration,
// run unknown callbacks, or escape their checked lifecycle.
package syshttpreject

import (
	"context"
	"net"
	"net/http"
)

//lean:system
func DefaultMux() {
	s := &http.Server{}
	_ = s.ListenAndServe()
}

//lean:system
func Patterns() {
	m := http.NewServeMux()
	m.HandleFunc("bad", func(http.ResponseWriter, *http.Request) {})
	m.HandleFunc("/dag", func(http.ResponseWriter, *http.Request) {})
	m.HandleFunc("/dag", func(http.ResponseWriter, *http.Request) {})
	m.HandleFunc("/logs/{task}", func(http.ResponseWriter, *http.Request) {})
	m.HandleFunc("/logs/{id}", func(http.ResponseWriter, *http.Request) {})
	m.HandleFunc("/", nil)
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
}

//lean:system
func Order() {
	m := http.NewServeMux()
	if true {
		m.HandleFunc("/dag", func(http.ResponseWriter, *http.Request) {})
	}
	s := &http.Server{Handler: m}
	m.HandleFunc("/", func(http.ResponseWriter, *http.Request) {})
	_ = s.ListenAndServe()
}

//lean:system
func Again() {
	m := http.NewServeMux()
	s := &http.Server{Handler: m}
	_ = s.Shutdown(context.Background())
	_ = s.Shutdown(context.Background())
	_ = s.ListenAndServe()
	_ = s.ListenAndServe()
}

//lean:system
func Escape() {
	m := http.NewServeMux()
	alias := m
	s := &http.Server{Handler: m}
	other := s
	s.Handler = alias
	_ = other
	_ = s.ListenAndServe()
}

//lean:system
func Callback() {
	m := http.NewServeMux()
	s := &http.Server{Handler: m, BaseContext: func(net.Listener) context.Context {
		panic("lost")
	}}
	_ = s.ListenAndServe()
}
