// Command element writes a nil map in an init function.
package main

var table map[string]int

func init() { table["a"] = 1 }

// main does nothing.
//
//lean:system
func main() {}
