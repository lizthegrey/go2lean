// Package chain gives the any of one package to another one that prints it. Neither
// sees the other.
package chain

import (
	"example.com/anycross/hidden"
	"example.com/anycross/show"
)

func Direct() int { _ = show.Show(hidden.Mk()); return hidden.Get() }

func Passed() int { x := hidden.Mk(); _ = show.Pass(x); return hidden.Get() }
