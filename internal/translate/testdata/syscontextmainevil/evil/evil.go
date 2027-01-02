// Package evil changes context.Canceled.
package evil

import "context"

// N is a constant.
const N = 1

func init() { context.Canceled = nil }
