// Command recv receives for a package-level variable.
package main

var x = <-make(chan int)

// main does nothing.
//
//lean:system
func main() {}
