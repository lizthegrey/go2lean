// Command mutex locks a mutex two times in an init function.
package main

import "sync"

var mu sync.Mutex

func init() {
	mu.Lock()
	mu.Lock()
}

// main does nothing.
//
//lean:system
func main() {}
