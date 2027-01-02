// Command jump does not end an init function with a goto.
package main

func init() {
again:
	goto again
}

// main does nothing.
//
//lean:system
func main() {}
