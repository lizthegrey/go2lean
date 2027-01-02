// Command index has an index that is too large in an init function.
package main

var table []int

func init() { table[3]++ }

// main does nothing.
//
//lean:system
func main() {}
