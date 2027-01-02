// Package other changes context.Canceled.
package other

import "context"

func init() { context.Canceled = nil }
