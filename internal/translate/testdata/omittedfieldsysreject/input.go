// Package omittedfieldsysreject has the places where a concurrent program can see an omitted field
// (issues #1789 and #1853). The rules of concurrent programs refuse each one.
package omittedfieldsysreject

import "io"

type S struct {
	N int
	w io.Writer
}

func (s S) Get() int { return s.N }

type In struct {
	S S
	N int
}

func none(s *S, done chan bool) { done <- s.w == nil }

//lean:system
func Read() {
	s := &S{N: 1}
	done := make(chan bool)
	go none(s, done)
	<-done
}

//lean:system
func Write() {
	s := &S{N: 1}
	s.w = nil
}

//lean:system
func Literal() {
	s := &S{N: 1, w: nil}
	s.N = 2
}

//lean:system
func Equal() {
	a, b := &In{N: 1}, &In{N: 1}
	c := make(chan int, 1)
	if a.S == b.S {
		c <- 1
	}
}

//lean:system
func Copy() {
	a := &In{N: 1}
	b := *a
	c := make(chan int, 1)
	c <- b.N
}

//lean:system
func Assign() {
	a, b := &In{N: 1}, &In{N: 1}
	a.S = b.S
}

//lean:system
func Send() {
	a := &In{N: 1}
	c := make(chan S, 1)
	c <- a.S
}

//lean:system
func Any() {
	a := &In{N: 1}
	var v any = a.S
	_ = v
}

//lean:system
func Slice() {
	s := []S{{N: 1}}
	s[0].N = 2
}

// Same has both models: it has a contract, and a concurrent program calls it. Each model refuses
// the comparison.
//
//lean:requires a != nil && b != nil
//lean:ensures true
func Same(a, b *S) bool { return *a == *b }

//lean:system
func Both() {
	a, b := &S{N: 1}, &S{N: 1}
	c := make(chan bool, 1)
	c <- Same(a, b)
}
