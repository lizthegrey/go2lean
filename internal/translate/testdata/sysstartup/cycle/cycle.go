// Command cycle prints a slice that has itself as an element.
package main

import "fmt"

var list = make([]any, 1)

var text string

func init() {
	copy(list, []any{list})
	text = fmt.Sprint(list)
}

// main does nothing.
//
//lean:system
func main() {}
