// Package input has trusted functions that read a variable of another package that no model has:
// each is an input (issue #1897).
package input

import (
	"example.com/hidden/step"
	"example.com/hidden/store"
)

//lean:trusted
//lean:ensures true
func Len() int { return store.Len() }

//lean:trusted
//lean:ensures true
func Far() int { return step.Len() }

//lean:trusted
//lean:ensures true
func Mode() bool { return store.Mode == nil }

//lean:trusted
//lean:ensures true
func Total() int { return len(store.Total) }

// Count names a variable that is in the state of store.
//
//lean:trusted
//lean:ensures true
func Count() int { return store.Count }

// Add gives nothing back: there is nothing to equate.
//
//lean:trusted
//lean:ensures true
func Add() { store.Add() }

// Check gives nothing back, but a caller can see its panic (issue #1898).
//
//lean:trusted
//lean:on_panic true
//lean:ensures true
func Check() {
	if store.Len() > 3 {
		panic("full")
	}
}

// Grow has no result, and can exit or panic.
//
//lean:trusted
//lean:may_panic
//lean:ensures true
func Grow() {
	if store.Len() > 3 {
		panic("full")
	}
	store.Add()
}
