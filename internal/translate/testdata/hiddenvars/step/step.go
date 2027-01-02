// Package step calls store. Its model does not have Count, because only a literal that is
// left out reads it.
package step

import "example.com/hidden/store"

func Len() (n int) { return store.Len() }

var steps int

func Step() int {
	steps++
	return steps
}

func Count() (n int) {
	defer func() { n = store.Get() }()
	return 0
}
