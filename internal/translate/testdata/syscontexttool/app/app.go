// Package app does not import the package that changes context.Canceled: no
// package does. A file of mid that is in no build imports a module that is not there.
package app

import "context"

//lean:system
func Nil() {
	if context.Canceled == nil {
		panic("nil")
	}
}
