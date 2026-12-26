// Package syscontextdot changes context.Canceled with a dot import.
package syscontextdot

import (
	"context"
	. "context"
)

func init() { Canceled = nil }

//lean:system
func Nil() {
	if context.Canceled == nil {
		panic("nil")
	}
}
