// Package app does not import the package that changes context.Canceled: main
// imports mid, which imports it on another platform.
package app

import "context"

//lean:system
func Nil() {
	if context.Canceled == nil {
		panic("nil")
	}
}
