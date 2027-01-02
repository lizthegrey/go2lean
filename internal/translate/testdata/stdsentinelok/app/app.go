// Package app uses io.EOF, which no package changes: it translates.
package app

import "io"

//lean:ensures !result
func IsNil() bool { return io.EOF == nil }
