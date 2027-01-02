// Package lib changes io.EOF.
package lib

import "io"

// N is a constant.
const N = 1

func init() { io.EOF = nil }
