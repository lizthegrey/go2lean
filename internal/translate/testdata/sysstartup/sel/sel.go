// Command sel waits in an init function.
package main

func init() { select {} }

// main does nothing.
//
//lean:system
func main() {}
