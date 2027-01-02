package main

// The key and the element count: 600 of both are over the limit, and 600 of one are not.
var m = make(map[[1 << 20]byte][1 << 20]byte, 600)

// main does nothing.
//
//lean:system
func main() {}
