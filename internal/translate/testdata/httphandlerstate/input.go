// Package httphandlerstate has trusted functions that get an http.Handler in a
// program with state. The handler can be a *Node, so the model of the calls
// says nothing of the state after them (issue #1906).
package httphandlerstate

import "net/http"

//lean:heap
type Node struct {
	N int
}

func (p *Node) ServeHTTP(http.ResponseWriter, *http.Request) { p.N++ }

// Run calls h.
//
//lean:trusted
//lean:ensures result == 0
func Run(h http.Handler) int {
	h.ServeHTTP(nil, nil)
	return 0
}

// Caller is wrong if h is p. Its contract has no proof.
//
//lean:requires p != nil
//lean:ensures result == old(p.N)
func Caller(p *Node, h http.Handler) int {
	Run(h)
	return p.N
}
