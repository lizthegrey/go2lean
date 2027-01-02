// Package app does not import the package that changes context.Canceled: main
// imports mid, which imports next with one build tag, which imports it with
// another one.
package app

import "context"

//lean:system
func Nil() {
	if context.Canceled == nil {
		panic("nil")
	}
}
