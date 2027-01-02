//go:build special

package other

import "context"

func init() { context.Canceled = nil }
