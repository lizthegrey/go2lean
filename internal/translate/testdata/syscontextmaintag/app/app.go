// Package app does not import the package of another module that changes context.Canceled for one build tag: main does.
package app

import "context"

//lean:system
func Nil() {
	if context.Canceled == nil {
		panic("nil")
	}
}
