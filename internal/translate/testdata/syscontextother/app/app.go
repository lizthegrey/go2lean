// Package app is imported by cmd, which changes the variable Canceled of
// another package with the name context: context.Canceled does not change.
package app

import "context"

//lean:system
func System() {
	if context.Canceled == nil {
		panic("canceled is nil")
	}
}
