// Package second does not import the package of another module that changes context.Canceled: main does.
package second

import "context"

//lean:system
func Nil() {
	if context.Canceled == nil {
		panic("nil")
	}
}
