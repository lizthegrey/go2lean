// Package app does not import the package that changes context.Canceled: cmd
// imports this one. TestContextErrSpelling writes the path of context in cmd
// with an escape (issue #1356).
package app

import "context"

//lean:system
func System() {
	if context.Canceled == nil {
		panic("canceled is nil")
	}
}
