// Command cycleappend prints a slice that has itself as an element, by append.
package main

import "fmt"

var list = make([]any, 0, 4)

var text string

func init() {
	one := append(list, 1)
	_ = append(list, one)
	text = fmt.Sprint(one)
}

// main does nothing.
//
//lean:system
func main() {}
