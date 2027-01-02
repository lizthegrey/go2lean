// Package hidden has trusted functions that give the library, or a package that does, a node of the
// package plain in an interface (issue #1895).
package hidden

import (
	"encoding/json"

	"example.com/trustednodes/plain"
	"example.com/trustednodes/pokes"
)

//lean:trusted
//lean:ensures true
func Decode(b []byte, c *plain.Plain) {
	var x any = c
	_ = json.Unmarshal(b, x)
}

//lean:trusted
//lean:ensures true
func Through(b []byte, c *plain.Plain) {
	xs := []any{c}
	pokes.Poke(b, xs)
}
