// Package far imports a package that changes context.Canceled and is of another module.
package far

import (
	"context"

	"example.com/other"
)

//lean:system
func Nil() {
	if context.Canceled == nil && other.N == 1 {
		panic("nil")
	}
}
