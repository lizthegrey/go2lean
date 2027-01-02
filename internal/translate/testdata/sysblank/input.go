// Package sysblank has structs with a blank field in concurrent programs that do
// not compare them (issue #1141).
package sysblank

// slot has padding.
type slot struct {
	n int
	_ int
}

func put(c chan<- slot, a slot) { c <- a }

//lean:system
func Send() {
	c := make(chan slot, 1)
	a := slot{n: 1}
	go put(c, a)
	b := <-c
	if a.n != b.n {
		panic("another value")
	}
}

// Copies: a literal sets the field, and a copy has it.
//
//lean:system
func Copies() {
	a := [2]slot{{1, 2}, {3, 4}}
	b := a
	b[0].n = 5
	if a[0].n != 1 || b[1].n != 3 {
		panic("one array")
	}
}
