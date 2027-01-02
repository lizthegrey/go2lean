// Command send sends in an init function.
package main

func init() { make(chan int) <- 1 }

// main does nothing.
//
//lean:system
func main() {}
