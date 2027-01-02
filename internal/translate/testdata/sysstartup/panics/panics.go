// Command panics panics in an init function.
package main

func init() { panic(1) }

// main does nothing.
//
//lean:system
func main() {}
