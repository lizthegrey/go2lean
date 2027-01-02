// Package apart uses io.EOF. A package of the module changes it, and no package
// imports the two: it translates.
package apart

import "io"

//lean:ensures !result
func IsNil() bool { return io.EOF == nil }
