// Package library has trusted functions that give a struct with a node of the package plain in it to
// the library, and to a package that gives it to the library (issue #1876).
package library

import (
	"encoding/json"

	"example.com/trustednodes/plain"
	"example.com/trustednodes/pokes"
)

//lean:trusted
//lean:ensures true
func Decode(b []byte, c *plain.Plain) { _ = json.Unmarshal(b, c) }

//lean:trusted
//lean:ensures true
func Through(b []byte, c *plain.Plain) { pokes.Poke(b, c) }
