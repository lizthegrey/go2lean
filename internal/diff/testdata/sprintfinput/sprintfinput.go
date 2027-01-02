package sprintfinput

import "fmt"

// Only the empty stand-in panics on the index.
func Second() byte {
	a := []any{"abc"}
	return fmt.Sprintf("%s", a...)[1]
}

// Only Go takes the panic branch. It must still be reported.
func PanicInGo() int {
	a := []any{"abc"}
	if fmt.Sprintf("%s", a...) == "abc" {
		panic("abc")
	}
	return 1
}
