// Command sys waits in an init function, and its //lean:system function is not
// main: the model starts at the function, and main can call it or not.
package main

func init() { select {} }

// Sys does nothing.
//
//lean:system
func Sys() {}

func main() { Sys() }
