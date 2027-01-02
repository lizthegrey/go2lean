// Command embedvalue takes a method of a nil interface that is embedded.
package main

type doer interface{ do() int }

type box struct{ doer }

var b box

var f = b.do

// main does nothing.
//
//lean:system
func main() {}
