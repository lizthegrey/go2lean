// Package line has a variable that package linew writes. A //line directive says
// that the file of linew is in this directory (issue #1366).
package line

// Limit is not a constant.
var Limit = 10

//lean:ensures result == 10
func Get() int { return Limit }
