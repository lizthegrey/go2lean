package sprintln

import "fmt"

// The newline is known even though the preceding text is not.
func Last() byte {
	args := []any{"abc"}
	s := fmt.Sprintln(args...)
	return s[len(s)-1]
}

// The placeholder has no preceding bytes, so only its index panics.
func Second() byte {
	args := []any{"abc"}
	return fmt.Sprintln(args...)[1]
}
