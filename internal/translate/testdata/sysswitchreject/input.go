// Package sysswitchreject has switches with no model in a concurrent program.
package sysswitchreject

import (
	"context"
	"sync"
)

type node struct {
	mu sync.Mutex
	n  int
}

//lean:system
func Pointers() {
	a := &node{}
	b := &node{}
	switch a {
	case b:
	}
}

//lean:system
func Done() {
	x, cancelX := context.WithCancel(context.Background())
	y, cancelY := context.WithCancel(context.Background())
	defer cancelX()
	defer cancelY()
	a, b := x.Done(), y.Done()
	switch a {
	case b:
	}
}

//lean:system
func ReadAndReceive() {
	n := 0
	ch := make(chan int, 1)
	go func() { n = 1; ch <- 1 }()
	switch n + <-ch {
	case 1:
	}
}

//lean:system
func CaseReadAndReceive() {
	n := 0
	ch := make(chan int, 1)
	go func() { n = 1; ch <- 1 }()
	switch {
	case n == <-ch:
	}
}

//lean:system
func Labeled() {
out:
	for {
		switch {
		default:
			break out
		}
	}
}

//lean:system
func Dynamic() {
	var x any = 1
	switch x.(type) {
	case int:
	}
}

//lean:system
func Slices() {
	var s []int
	switch {
	case s == nil:
	}
}

// Go compares the state of the locks.
//
//lean:system
func Locks() {
	var a, b sync.Mutex
	var wg sync.WaitGroup
	switch a {
	case b:
	}
	switch a {
	}
	switch wg {
	default:
	}
}

//lean:system
func LockCases() {
	var a, b sync.Mutex
	switch {
	case a == b:
	}
	switch true {
	case a != b:
	}
}
