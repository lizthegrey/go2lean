// Command lit waits in a function literal that an init function calls.
package main

func init() {
	wait := func() { select {} }
	wait()
}

// main does nothing.
//
//lean:system
func main() {}
