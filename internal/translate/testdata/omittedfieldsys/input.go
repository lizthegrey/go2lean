// Package omittedfieldsys has a concurrent program with a struct that has an omitted field
// (issue #1789). Its model has cells for the fields, from the Go types, and not the structure
// that leaves the field out, so a program that does not use the field is right (issue #1853).
package omittedfieldsys

import "io"

type S struct {
	N int
	w io.Writer
}

// Get is sequential code: it is the reason that the model has S as a structure.
func (s S) Get() int { return s.N }

func worker(s *S, done chan int) { done <- s.N }

//lean:system
func Run() {
	s := &S{N: 1}
	done := make(chan int)
	go worker(s, done)
	<-done
}
