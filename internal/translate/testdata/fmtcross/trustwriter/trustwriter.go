// Package trustwriter has a //lean:trusted function that gives an io.Writer of another
// package, whose Write writes its argument (issue #1396).
package trustwriter

import (
	"io"

	"example.com/fmtcross/depwriter"
)

//lean:trusted
func Mk() io.Writer { return depwriter.W{} }
