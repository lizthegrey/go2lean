// Package lockinit gives the logger a writer of package lockwriter, which only a body names.
package lockinit

import (
	"log"

	"example.com/fmtcross/lockwriter"
)

func init() { log.SetOutput(lockwriter.W{}) }
