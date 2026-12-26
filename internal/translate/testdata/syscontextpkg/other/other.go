// Package other changes context.Canceled.
package other

import "context"

// N is a constant.
const N = 1

func init() { context.Canceled = nil }
