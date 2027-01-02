// Command spawn starts a goroutine in an init function.
package main

func init() { go func() { panic(1) }() }

// main does nothing.
//
//lean:system
func main() {}
