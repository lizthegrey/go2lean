// Package fmtargsproof: a proof knows nothing of the text of
// fmt.Sprintf(format, args...) (issue #1630), but that it has at most 2^61 bytes. The proofs of the functions Bad…
// fail.
package fmtargsproof

import "fmt"

//lean:requires n < 100
//lean:ensures result == n+1
func Length(n int, args ...any) int {
	_ = fmt.Sprintf("%v", args...)
	return n + 1
}

// The text is short enough for a concatenation that does not panic.
//
//lean:ensures len(result) >= 3
func Prefix(args ...any) string {
	return "a: " + fmt.Sprintf("%v", args...)
}

//lean:ensures result
func BadSame(args ...any) bool {
	return fmt.Sprintf("%v", args...) == fmt.Sprintf("%v", args...)
}

//lean:ensures result == "a"
func BadConstant(args ...any) string {
	return fmt.Sprintf("a", args...)
}

//lean:ensures result <= 1000
func BadLength(args ...any) int {
	return len(fmt.Sprintf("a", args...))
}

//lean:ensures len(result) > 0
func Line(args ...any) string {
	return fmt.Sprintln(args...)
}

//lean:ensures result
func BadSameLine(args ...any) bool {
	return fmt.Sprintln(args...) == fmt.Sprintln(args...)
}
