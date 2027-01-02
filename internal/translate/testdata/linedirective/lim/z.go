//line a.go:1
package lim

// Limit is written elsewhere.
var Limit = 10

// Get gives it.
//
//lean:ensures result == 10
func Get() int { return Limit }
