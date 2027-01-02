// Package given gives encode a value of store.Size, whose method reads a variable that no model
// has.
package given

import (
	"example.com/hidden/encode"
	"example.com/hidden/store"
)

func Size() int { return encode.Len(store.Size{}) }
