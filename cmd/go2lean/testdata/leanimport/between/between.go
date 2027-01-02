// Package between calls package quiet, and divides nothing.
package between

import "example.com/leanimport/quiet"

// End calls it.
//
//lean:ensures true
func End(s []byte) int { return quiet.End(s) }
