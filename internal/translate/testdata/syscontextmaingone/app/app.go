// Package app does not import the package of another module that go2lean cannot read: main does.
package app

import "context"

//lean:system
func Nil() {
	if context.Canceled == nil {
		panic("nil")
	}
}
