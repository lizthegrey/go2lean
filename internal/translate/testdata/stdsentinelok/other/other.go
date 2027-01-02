// Package other changes a variable EOF that is not io.EOF, and reads io.EOF.
package other

import (
	std "io"

	"example.com/stdsentinelok/io"
)

func init() { io.EOF = std.EOF }
