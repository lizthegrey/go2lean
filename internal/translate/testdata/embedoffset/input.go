// Package embedoffset asks for the offset of a promoted field, which is not the
// offset in the embedded struct.
package embedoffset

import "unsafe"

type inner struct{ a, b int }

type outer struct {
	k int
	inner
}

func Offset(o outer) uintptr { return unsafe.Offsetof(o.b) }
