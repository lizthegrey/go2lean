// Package oklib has start-up code that ends.
package oklib

import "errors"

// ErrNone is an error.
var ErrNone = errors.New("none")

// Primes are numbers.
var Primes = []int{2, 3, 5}

// Sum is the sum of Primes.
var Sum int

func init() {
	for _, p := range Primes {
		Sum += p
	}
}
