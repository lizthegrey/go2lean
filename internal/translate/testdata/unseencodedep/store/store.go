// Package store has a variable that changes.
package store

var n int

//lean:ensures true
func Set(v int) { n = v }

//lean:ensures true
func Get() int { return n }

// Max does not change.
const Max = 3
