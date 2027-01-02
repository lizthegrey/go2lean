package app

import (
	"io"

	"example.com/reslicepkg/lib"
)

//lean:may_panic
//lean:ensures result == 99
func Caller() int {
	s := make([]int, 1, 4)
	return lib.Wrap(s, 3)
}

//lean:may_panic
func Fine(s []int) int { return lib.Whole(s) }

//lean:requires 0 <= n && n <= len(s)
func NoPanic(s []int, n int) int { return lib.Take(s, n) }

//lean:may_panic
func Sorted(a []int) { lib.SortBy(a) }

//lean:on_panic len(a) > 1
func SortedOnPanic(a []int) { lib.SortBy(a) }

//lean:may_panic
func Instant(sec int64) int64 { return lib.Instant(sec) }

func SortedNoPanic(a []int) { lib.SortBy(a) }

//lean:on_panic len(a) == 0
func OnPanic(a []int) { lib.Deferred(a) }

//lean:requires len(a) > 0
func DeferredNoPanic(a []int) { lib.Deferred(a) }

// Go returns 3.
//
//lean:may_panic
//lean:ensures result == 99
func Method() int {
	s := make([]int, 1, 4)
	return lib.NewCutter().Cut(s, 3)
}

//lean:requires len(s) == 1
func MethodNoPanic(s []int) int { return lib.NewCutter().Cut(s, 1) }

type embeds interface{ lib.Cutter }

type half struct{ k int }

//lean:requires 0 <= n && n <= len(s)
func (h half) Cut(s []int, n int) int { return len(s[:n]) }

func newHalf() embeds { return half{1} }

// Go returns 3.
//
//lean:may_panic
//lean:ensures result == 99
func Embedded() int {
	s := make([]int, 1, 4)
	return newHalf().Cut(s, 3)
}

// getter is an interface of this package, so lib.Holder is not a value of it.
type getter interface{ Get() int }

type three struct{ k int }

func (three) Get() int { return 3 }

func newGetter() getter { return three{1} }

//lean:may_panic
//lean:ensures result == 3
func OwnGetter() int { return newGetter().Get() }

type cutter interface{ Cut(s []int, n int) int }

// A value of package lib is not a cutter in the model, also with a conversion.
//
//lean:may_panic
//lean:ensures result == 99
func Converted() int {
	s := make([]int, 1, 4)
	return cutter(lib.NewCutter()).Cut(s, 3)
}

//lean:ensures true
func ToLib() lib.Cutter { return lib.Cutter(newHalf()) }

// source has its method from io.Reader, but it is an interface of this package, so
// lib.Holder is not a value of it.
type source interface{ io.Reader }

func (three) Read(b []byte) (int, error) { return 3, nil }

func newSource() source { return three{1} }

//lean:may_panic
//lean:ensures result == 3
func OwnSource(b []byte) int {
	n, _ := newSource().Read(b)
	return n
}

// Go returns 3.
//
//lean:may_panic
//lean:ensures result == 99
func Peeked() int {
	s := make([]int, 1, 4)
	return lib.NewPeeker().Peek(s, 3)
}
