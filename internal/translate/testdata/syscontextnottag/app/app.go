// Package app does not import the package that changes context.Canceled: main
// imports mid, which imports it in a file with ignore and a tag that is not set.
package app

import "context"

//lean:system
func Nil() {
	if context.Canceled == nil {
		panic("nil")
	}
}
