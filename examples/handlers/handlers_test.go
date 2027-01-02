package handlers

import (
	"net/http"
	"testing"
)

func TestHandlers(t *testing.T) {
	a, b := http.NewServeMux(), http.NewServeMux()
	if got := Pick(a, b); got != http.Handler(a) {
		t.Errorf("Pick = %v", got)
	}
	if got := Pick(nil, b); got != http.Handler(b) {
		t.Errorf("Pick of nil = %v", got)
	}
	m := Match{Handler: a}
	if Fill(Conf{}, &m) || m.Handler != nil {
		t.Errorf("Fill of no handler: %v", m.Handler)
	}
	if !Fill(Conf{NotFound: b}, &m) || m.Handler != http.Handler(b) {
		t.Errorf("Fill: %v", m.Handler)
	}
	if got := Last(nil); got != nil {
		t.Errorf("Last of nothing = %v", got)
	}
	if OrNotFound(nil) == nil || Move("/a") == nil || Move("") != nil || Zero() != nil {
		t.Error("nil where there is a handler, or a handler where there is none")
	}
}
