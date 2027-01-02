// Package app does not import the package of another module that changes context.Canceled through a third module: main does.
package app

import "context"

//lean:system
func Nil() {
	if context.Canceled == nil {
		panic("nil")
	}
}
