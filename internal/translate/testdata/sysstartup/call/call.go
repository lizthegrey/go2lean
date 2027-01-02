// Command call waits in a function that an init function calls.
package main

func wait() { select {} }

func init() { wait() }

// main does nothing.
//
//lean:system
func main() {}
