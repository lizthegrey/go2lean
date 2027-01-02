// Package sameok has a variable that a main package in the same directory only
// reads, in a file with a //line directive, and a file that changes the variable
// of another package with the same name.
package sameok

// Limit is a constant.
var Limit = 10

//lean:ensures result == 10
func Get() int { return Limit }
