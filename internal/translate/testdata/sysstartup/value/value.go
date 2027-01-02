// Command value waits in a function value that gives a package-level variable.
package main

var f = func() int { select {} }

var x = f()

// main does nothing.
//
//lean:system
func main() {}
