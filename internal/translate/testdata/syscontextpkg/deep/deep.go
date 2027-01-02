// Package deep imports a package that changes context.Canceled through another one.
package deep

import (
	"context"

	"example.com/syscontextpkg/mid"
)

//lean:system
func Nil() {
	if context.Canceled == nil && mid.N == 1 {
		panic("nil")
	}
}
