// Package app is imported by cmd. One file of cmd only reads context.Canceled,
// and another file writes through a pointer to it, with another alias.
package app

import "context"

//lean:system
func System() {
	if context.Canceled == nil {
		panic("canceled is nil")
	}
}
