// Command mapinc adds to an element of a nil map in an init function.
package main

var table map[string]int

func init() { table["a"]++ }

// main does nothing.
//
//lean:system
func main() {}
