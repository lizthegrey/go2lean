// Command chanrange ranges over a channel in an init function.
package main

func init() {
	for range make(chan int) {
	}
}

// main does nothing.
//
//lean:system
func main() {}
