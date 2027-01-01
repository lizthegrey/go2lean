// Package omittedfieldsys has a concurrent program with a struct that has an omitted field
// (issue #1789): the checks of such programs do not know the field.
package omittedfieldsys

import "io"

type S struct {
	N int
	w io.Writer
}

// Get is sequential code: it is the reason that the model has S as a structure. A struct that only
// a concurrent program uses has no structure, and its program is checked field by field.
func (s S) Get() int { return s.N }

func worker(s *S, done chan int) { done <- s.N }

//lean:system
func Run() {
	s := &S{N: 1}
	done := make(chan int)
	go worker(s, done)
	<-done
}
