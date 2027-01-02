// Package other changes fs.ErrNotExist.
package other

import "io/fs"

func init() { fs.ErrNotExist = nil }
