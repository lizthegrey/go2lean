// Command calledkey has a key that no map can have, in a function that it calls.
package main

func size(k any) int { return len(map[any]int{k: 1}) }

var n = size(any([]int(nil)))

// main does nothing.
//
//lean:system
func main() {}
