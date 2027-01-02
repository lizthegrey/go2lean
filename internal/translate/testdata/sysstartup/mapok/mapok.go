package main

// The same map with fewer entries.
var m = make(map[[1 << 20]byte][1 << 20]byte, 500)

// main does nothing.
//
//lean:system
func main() {}
