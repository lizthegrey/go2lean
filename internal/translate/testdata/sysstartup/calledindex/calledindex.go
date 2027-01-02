// Command calledindex has an index that is too large, in a function that it calls.
package main

func first(s []int) int { return s[0] }

var x = first(nil)

// main does nothing.
//
//lean:system
func main() {}
