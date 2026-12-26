// Package lib changes context.Canceled.
package lib

import "context"

// N is a constant.
const N = 1

func init() { context.Canceled = nil }
