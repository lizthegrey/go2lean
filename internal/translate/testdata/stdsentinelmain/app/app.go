// Package app uses an error variable that a package of another module changes:
// main imports it.
package app

import "io/fs"

//lean:ensures !result
func IsNil() bool { return fs.ErrNotExist == nil }
