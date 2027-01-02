// Command deferred waits in a defer of an init function.
package main

func wait() { select {} }

func init() { defer wait() }

// main does nothing.
//
//lean:system
func main() {}
