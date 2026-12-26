// Package app imports a package that changes context.Canceled.
package app

import (
	"context"

	"example.com/syscontextpkg/lib"
)

//lean:system
func Nil() {
	if context.Canceled == nil && lib.N == 1 {
		panic("nil")
	}
}
