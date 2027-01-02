// Package app calls the methods of interfaces of the package lib (issue #1856).
package app

import (
	"os"

	"example.com/ifacepkg/lib"
)

// Call panics: the value is nil.
func Call() int { return lib.NilT().M() }

// Embedded calls the method that U has from T.
func Embedded() int { return lib.OneU().M() }

// Deferred panics at the defer, before the exit.
func Deferred() int {
	defer lib.NilT().M()
	os.Exit(7)
	return 0
}

// DeferredEmbedded panics at the defer.
func DeferredEmbedded() int {
	defer lib.NilU().M()
	os.Exit(7)
	return 0
}

// DeferredValue ends the program.
func DeferredValue() int {
	defer lib.OneU().M()
	os.Exit(7)
	return 0
}

type I interface{ lib.T }

type B struct{ n int }

func (b B) M() int { return b.n }

func own(i I) I { return i }

// Own is a defer with an interface of this package that embeds one of lib.
func Own() int {
	defer own(nil).M()
	os.Exit(7)
	return 0
}
