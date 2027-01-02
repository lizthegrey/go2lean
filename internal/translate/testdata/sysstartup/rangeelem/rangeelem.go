// Command rangeelem writes a nil map in a range of an init function.
package main

var table map[string]int

func init() {
	for table["a"] = range 3 {
	}
}

// main does nothing.
//
//lean:system
func main() {}
