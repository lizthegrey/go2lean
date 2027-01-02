// Package app uses an error variable that a package of another module changes:
// main imports mid, and a file of mid with a build tag imports it.
package app

import "io/fs"

//lean:ensures !result
func IsNil() bool { return fs.ErrNotExist == nil }
