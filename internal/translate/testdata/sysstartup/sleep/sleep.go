// Command sleep calls a function of the standard library that waits.
package main

import "os/signal"

func init() { signal.Notify(nil) }

// main does nothing.
//
//lean:system
func main() {}
