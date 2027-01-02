// Package syspanicarg has arguments of panic that Go computes before the panic
// (issue #1234).
package syspanicarg

import (
	"errors"
	"fmt"
	"sync/atomic"
)

type box struct{ n int }

// Add changes n, so the condition is false when it panics.
//
//lean:system
//lean:always n.Load() == 0
func Add() {
	var n atomic.Int64
	panic(n.Add(1))
}

// Wait never panics: no goroutine sends.
//
//lean:system
func Wait() {
	ch := make(chan int)
	panic(<-ch)
}

// Race reads n in the argument, and the goroutine writes it.
//
//lean:system
func Race() {
	n := 0
	go func() { n = 1 }()
	panic(n)
}

// RaceText is Race with a text.
//
//lean:system
func RaceText() {
	b := &box{}
	go func() { b.n = 1 }()
	panic("n is " + fmt.Sprintf("%d", b.n))
}

func next(ch chan int) int {
	v := <-ch
	return v
}

// Call waits in a function that the argument calls.
//
//lean:system
func Call() {
	ch := make(chan int)
	panic(fmt.Errorf("got %d", next(ch)))
}

// Convert receives in a conversion.
//
//lean:system
func Convert() {
	ch := make(chan int)
	panic(any(<-ch))
}

// Deferred reads n at the defer.
//
//lean:system
func Deferred() {
	n := 0
	go func() { n = 1 }()
	defer panic(n)
}

type failure struct {
	text string
	n    int
}

// Literal reads n in a literal, with a text that is not in the model.
//
//lean:system
func Literal() {
	n := 0
	go func() { n = 1 }()
	panic(&failure{text: fmt.Sprintf("bad"), n: n})
}

// Keys receives in a key and in a value of a map.
//
//lean:system
func Keys() {
	ch := make(chan int)
	panic(map[int]int{next(ch): next(ch)})
}

// ErrorText is right: the text of the error is not in the model.
//
//lean:system
func ErrorText() {
	err := errors.New("x")
	done := make(chan int)
	go func() {
		if err == nil {
			panic(err.Error())
		}
		done <- 1
	}()
	<-done
}

// ErrorRace reads a shared error in the argument.
//
//lean:system
func ErrorRace() {
	err := errors.New("x")
	go func() { err = nil }()
	panic(errors.Join(err, nil).Error())
}

// LeftOperand reads n on the left of a +.
//
//lean:system
func LeftOperand() {
	b := &box{}
	go func() { b.n = 1 }()
	panic(fmt.Sprintf("%d", b.n) + "x")
}

// Local has nothing to compute that another goroutine can see.
//
//lean:system
func Local() {
	names := map[string]int{"a": 1}
	n, s := 1, "x"
	xs := []int{1, 2}
	if names["a"] == 1 {
		panic(fmt.Sprintf("%d %s %d", n+1, s, len(xs)) + s)
	}
	panic(xs[n])
}
