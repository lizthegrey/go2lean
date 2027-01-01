// Package sysomits has a concurrent program with a struct of another package that has a field
// with no model, which the program does not use (issue #1853).
package sysomits

import "example.com/multipkg/omits"

type Node struct {
	N int
	S omits.S
}

//lean:system
func Run() {
	s := &Node{N: 1, S: omits.S{N: 2}}
	done := make(chan int)
	go func() { done <- s.N + s.S.N }()
	if v := <-done; v != 3 {
		panic("the sum is wrong")
	}
}
