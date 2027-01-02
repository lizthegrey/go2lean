// Package loginit gives the logger a writer of package logwriter, which only a body names.
package loginit

import (
	"log"

	"example.com/fmtcross/logwriter"
)

func init() { log.SetOutput(logwriter.W{}) }
