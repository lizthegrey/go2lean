// Package handlers keeps values of http.Handler and never calls one, as a
// router does when it chooses the handler of a request (issue #1906).
package handlers

import "net/http"

type Match struct {
	Handler http.Handler
	N       int
}

type Conf struct {
	NotFound http.Handler
	Name     string
}

// Pick gives h, or d if h is nil.
//
//lean:ensures h != nil ==> result != nil
//lean:ensures h == nil && d == nil ==> result == nil
func Pick(h, d http.Handler) http.Handler {
	if h == nil {
		return d
	}
	return h
}

// Fill sets the handler of m.
//
//lean:requires m != nil
//lean:ensures c.NotFound == nil ==> result == false
func Fill(c Conf, m *Match) bool {
	if nil != c.NotFound {
		m.Handler = c.NotFound
		return true
	}
	m.Handler = nil
	return false
}

// Zero gives nil.
//
//lean:ensures result == nil
func Zero() http.Handler {
	var h http.Handler
	m := Match{}
	if m.Handler == nil {
		h = m.Handler
	}
	return h
}

// Last gives the last of hs, or nil if there is none.
//
//lean:ensures len(hs) == 0 ==> result == nil
func Last(hs []http.Handler) http.Handler {
	var h http.Handler
	//lean:invariant len(hs) == 0 ==> h == nil
	for _, x := range hs {
		h = x
	}
	return h
}

// Lookup gives the handler for the name, or nil if there is none.
//
//lean:ensures !has(m, name) ==> result == nil
func Lookup(m map[string]http.Handler, name string) http.Handler {
	return m[name]
}

// OrNotFound gives h, or the handler of net/http for a path that is not found.
//
//lean:ensures result != nil
func OrNotFound(h http.Handler) http.Handler {
	if h != nil {
		return h
	}
	return http.NotFoundHandler()
}

// Move redirects to url, or gives nil if url is empty.
//
//lean:ensures (result == nil) == (url == "")
func Move(url string) http.Handler {
	if url == "" {
		return nil
	}
	return http.RedirectHandler(url, http.StatusMovedPermanently)
}
