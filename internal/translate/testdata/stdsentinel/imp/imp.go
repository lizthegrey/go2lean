// Package imp uses io.EOF and imports a package that changes it.
package imp

import (
	"io"

	"example.com/stdsentinel/lib"
)

// M is a constant.
const M = lib.N

//lean:ensures !result
func IsNil() bool { return io.EOF == nil }
