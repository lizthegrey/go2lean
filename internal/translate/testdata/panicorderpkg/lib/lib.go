// Package lib has functions for the package app.
package lib

import "os"

// Stop ends the program.
//
//lean:requires false
func Stop() int {
	os.Exit(3)
	return 1
}

// One returns.
func One() int { return 1 }

// First has an operand that can panic before a call that ends the program.
//
//lean:requires false
func First(s []int) int { return s[0] + Stop() }

//lean:trusted
//lean:requires n > 0
func Trusted(n int) int { return n }
