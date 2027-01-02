// Command makelarge makes a slice that is too large.
package main

var b = make([][1 << 20]int64, 1<<30)

// main does nothing.
//
//lean:system
func main() {}
