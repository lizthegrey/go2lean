// Command methodvalue takes a method of a nil interface value.
package main

type doer interface{ do() int }

var d doer

var f = d.do

// main does nothing.
//
//lean:system
func main() {}
