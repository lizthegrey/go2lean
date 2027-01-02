// Package samename has a variable that another package with the same name
// writes.
package samename

// Limit is not a constant.
var Limit = 10

//lean:ensures result == 10
func Get() int { return Limit }
