// Package chain gives an error of package src to package enc.
package chain

import (
	"example.com/crossmethods/enc"
	"example.com/crossmethods/src"
)

func F() int { enc.Err(src.Mk()); return src.Get() }
