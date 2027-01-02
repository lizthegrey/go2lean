// Package same has a variable that a main package in the same directory writes
// (issue #1366).
package same

// Limit is not a constant.
var Limit = 10

//lean:ensures result == 10
func Get() int { return Limit }
