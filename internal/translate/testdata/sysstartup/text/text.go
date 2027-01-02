// Command text prints a value whose String method waits.
package main

import "fmt"

type T int

func (T) String() string { select {} }

var text = fmt.Sprint(T(1))

// main does nothing.
//
//lean:system
func main() {}
