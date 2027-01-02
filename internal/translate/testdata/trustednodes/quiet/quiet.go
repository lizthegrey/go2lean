// Package quiet has trusted functions that use no node: they have no state.
package quiet

import (
	"example.com/trustednodes/plain"
	"example.com/trustednodes/pokes"
)

//lean:trusted
//lean:ensures true
func IsNil(c *plain.Plain) bool { return c == nil }

//lean:trusted
//lean:ensures true
func Len(b []byte, c *plain.Plain) int { return pokes.Len(b, c) }
