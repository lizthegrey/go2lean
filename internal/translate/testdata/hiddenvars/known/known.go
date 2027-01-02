// Package known has trusted functions that read only constants of another package: two calls
// with the same arguments give the same result.
package known

import (
	"example.com/hidden/broken"
	"example.com/hidden/fixed"
	"example.com/hidden/only"
)

//lean:trusted
//lean:ensures true
func Name(i int) string { return only.Name(i) }

//lean:trusted
//lean:ensures true
func Broken(i int) string { return broken.Name(i) }

//lean:trusted
//lean:ensures true
func Full(n int) bool { return fixed.Full(n) }

//lean:trusted
//lean:ensures true
func Word(s string) bool { return fixed.Word(s) }

//lean:trusted
//lean:on_panic i < 0
//lean:ensures true
func Must(i int) {
	if i < 0 {
		panic(only.Name(1))
	}
}
