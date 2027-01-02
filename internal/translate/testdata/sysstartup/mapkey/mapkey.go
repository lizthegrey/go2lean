// Command mapkey has a key that no map can have.
package main

var table = map[any]int{any([]int(nil)): 1}

// main does nothing.
//
//lean:system
func main() {}
